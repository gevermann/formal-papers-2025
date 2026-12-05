module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. C. Bento, J. X. Cruz Neto, J. O. Lopes,
   B. S. Mordukhovich, P. R. Silva Filho, "Regularized Multiobjective Optimization with
   Directionally Lipschitzian Data", arXiv:2511.16336, https://arxiv.org/abs/2511.16336v1. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_16336/README.md.
-/

public import Papers.arxiv_2511_16336.Defs
public import PaperLib.Optimization.VariationalAnalysis.LimitingCalculus
public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
import PaperLib.Optimization.VariationalAnalysis.NormalIntersection

/-!
# Subdifferential Calculus, Distance Subdifferentials, and Exact Penalization

Formalization of the variational-analytic calculus rules, distance-function limiting
subdifferential identity, directional-Lipschitz calculus, and exact metric penalization results
from Sections 2–4 of Bento, Cruz Neto, Lopes, Mordukhovich, and Silva Filho (`arXiv:2511.16336v1`):

- **Limiting subdifferential sum rule under horizon qualification**
  (Proposition `\ref{cor:subgradients_sum}`, `\eqref{eq:qualification_condition}`,
  `\eqref{eq:subdifferential_sum}`): `HasHorizonQualification`, `HasDualHorizonQualification`,
  `innerHorizonSubdiff_coe_eq_singleton_zero_of_isLocallyLipschitzAt`,
  `hasHorizonQualification_of_isLocallyLipschitzAt`, the full finite sum rules under singular
  subdifferential qualification (`innerLimitingSubdiff_sum_ereal_subset_of_hasHorizonQualification`,
  `innerHorizonSubdiff_sum_ereal_subset_of_hasHorizonQualification`,
  `limitingSubdiff_sum_ereal_subset_of_hasDualHorizonQualification`), the non-Lipschitz witness
  `exists_nontrivial_horizonQualification_sum_rule_witness`, and the all-but-one locally Lipschitz
  specializations (`limitingSubdiff_sum_ereal_subset_of_isLocallyLipschitzAt`,
  `innerLimitingSubdiff_sum_ereal_subset_of_isLocallyLipschitzAt`,
  `innerLimitingSubdiff_sum_subset_of_isLocallyLipschitzAt`).
- **Graph robustness of limiting subdifferentials** (Proposition `\ref{weakgraph}`):
  `mem_limitingSubdiff_of_tendsto_attentive`, `mem_innerLimitingSubdiff_of_tendsto_attentive`, and
  `mem_innerLimitingSubdiff_of_tendstoAttentively`.
- **Distance-function limiting subdifferential formula** (`\eqref{sub-dist}`):
  `innerLimitingSubdiff_infDist_eq_inter_closedBall`.
- **Directional-Lipschitz ball estimate and calculus** (Propositions `\ref{constantdire}` and
  `\ref{max}`): `directionalLipschitz_ball_bound`, `directionalLipschitz_ball_bound_real`,
  `directionalLipschitz_add`, the counterexample `not_directionalLipschitz_max_without_continuity`
  when the strictly inactive branch fails continuity at the reference point, and the repaired
  rules `directionalLipschitz_max`, `directionalLipschitz_max_of_continuousAt`,
  `directionalLipschitz_max_of_eq`, and `directionalLipschitz_sup'`.
- **Exact metric-distance penalization** (Theorem `\ref{minindirectionally}`): the counterexamples
  `not_exact_penalization_without_hypertangent` and `not_minindirectionally_without_hypertangent`
  without hypertangent inwardness, the non-Lipschitz witness
  `exists_nontrivial_exact_penalization_hypertangent_witness`, and the repaired hypertangent and
  locally Lipschitz penalization theorems `exact_penalization_of_isClarkeHypertangentAt`,
  `exact_penalization_of_isLocallyLipschitzAt`, and
  `exact_penalization_of_isLocallyLipschitzWithAt`.

## Main declarations

- `Papers.arxiv_2511_16336.HasHorizonQualification`
- `Papers.arxiv_2511_16336.HasDualHorizonQualification`
- `Papers.arxiv_2511_16336.innerHorizonSubdiff_coe_eq_singleton_zero_of_isLocallyLipschitzAt`
- `Papers.arxiv_2511_16336.hasHorizonQualification_of_isLocallyLipschitzAt`
- `Papers.arxiv_2511_16336.innerLimitingSubdiff_sum_ereal_subset_of_hasHorizonQualification`
- `Papers.arxiv_2511_16336.innerHorizonSubdiff_sum_ereal_subset_of_hasHorizonQualification`
- `Papers.arxiv_2511_16336.limitingSubdiff_sum_ereal_subset_of_hasDualHorizonQualification`
- `Papers.arxiv_2511_16336.exists_nontrivial_horizonQualification_sum_rule_witness`
- `Papers.arxiv_2511_16336.limitingSubdiff_sum_ereal_subset_of_isLocallyLipschitzAt`
- `Papers.arxiv_2511_16336.innerLimitingSubdiff_sum_ereal_subset_of_isLocallyLipschitzAt`
- `Papers.arxiv_2511_16336.innerLimitingSubdiff_sum_subset_of_isLocallyLipschitzAt`
- `Papers.arxiv_2511_16336.mem_limitingSubdiff_of_tendsto_attentive`
- `Papers.arxiv_2511_16336.mem_innerLimitingSubdiff_of_tendsto_attentive`
- `Papers.arxiv_2511_16336.mem_innerLimitingSubdiff_of_tendstoAttentively`
- `Papers.arxiv_2511_16336.innerLimitingSubdiff_infDist_eq_inter_closedBall`
- `Papers.arxiv_2511_16336.directionalLipschitz_ball_bound`
- `Papers.arxiv_2511_16336.directionalLipschitz_ball_bound_real`
- `Papers.arxiv_2511_16336.directionalLipschitz_add`
- `Papers.arxiv_2511_16336.not_directionalLipschitz_max_without_continuity`
- `Papers.arxiv_2511_16336.directionalLipschitz_max`
- `Papers.arxiv_2511_16336.directionalLipschitz_max_of_continuousAt`
- `Papers.arxiv_2511_16336.directionalLipschitz_max_of_eq`
- `Papers.arxiv_2511_16336.directionalLipschitz_sup'`
- `Papers.arxiv_2511_16336.not_exact_penalization_without_hypertangent`
- `Papers.arxiv_2511_16336.not_minindirectionally_without_hypertangent`
- `Papers.arxiv_2511_16336.exists_nontrivial_exact_penalization_hypertangent_witness`
- `Papers.arxiv_2511_16336.exact_penalization_of_isClarkeHypertangentAt`
- `Papers.arxiv_2511_16336.exact_penalization_of_isLocallyLipschitzAt`
- `Papers.arxiv_2511_16336.exact_penalization_of_isLocallyLipschitzWithAt`

## Source correspondence

Anchored to `MainRevised.tex` (`arXiv:2511.16336v1`):
- Proposition `\label{cor:subgradients_sum}` (`\eqref{eq:qualification_condition}`,
  `\eqref{eq:subdifferential_sum}`, lines 205–216): `HasHorizonQualification`,
  `HasDualHorizonQualification`,
  `innerHorizonSubdiff_coe_eq_singleton_zero_of_isLocallyLipschitzAt`,
  `hasHorizonQualification_of_isLocallyLipschitzAt`,
  `innerLimitingSubdiff_sum_ereal_subset_of_hasHorizonQualification`,
  `innerHorizonSubdiff_sum_ereal_subset_of_hasHorizonQualification`,
  `limitingSubdiff_sum_ereal_subset_of_hasDualHorizonQualification`,
  `exists_nontrivial_horizonQualification_sum_rule_witness`,
  `limitingSubdiff_sum_ereal_subset_of_isLocallyLipschitzAt`,
  `innerLimitingSubdiff_sum_ereal_subset_of_isLocallyLipschitzAt`,
  `innerLimitingSubdiff_sum_subset_of_isLocallyLipschitzAt`.
- Proposition `\label{weakgraph}` (lines 219–221):
  `mem_limitingSubdiff_of_tendsto_attentive`, `mem_innerLimitingSubdiff_of_tendsto_attentive`,
  `mem_innerLimitingSubdiff_of_tendstoAttentively`.
- Equation `\eqref{sub-dist}` (lines 243–251):
  `innerLimitingSubdiff_infDist_eq_inter_closedBall`.
- Proposition `\label{constantdire}` (lines 343–352):
  `directionalLipschitz_ball_bound`, `directionalLipschitz_ball_bound_real`.
- Proposition `\label{max}` (lines 356–381):
  `directionalLipschitz_add`, `not_directionalLipschitz_max_without_continuity`,
  `directionalLipschitz_max`, `directionalLipschitz_max_of_continuousAt`,
  `directionalLipschitz_max_of_eq`, `directionalLipschitz_sup'`.
- Theorem `\label{minindirectionally}` (lines 410–428):
  `not_exact_penalization_without_hypertangent`, `not_minindirectionally_without_hypertangent`,
  `exists_nontrivial_exact_penalization_hypertangent_witness`,
  `exact_penalization_of_isClarkeHypertangentAt`, `exact_penalization_of_isLocallyLipschitzAt`,
  `exact_penalization_of_isLocallyLipschitzWithAt`.

## Formalization notes

Formalization notes regarding Proposition `\ref{max}`(ii) and Theorem `\ref{minindirectionally}`
are recorded in `Papers/arxiv_2511_16336/README.md` (`## Formalization Notes`), witnessed by
`not_directionalLipschitz_max_without_continuity`,
`not_exact_penalization_without_hypertangent`, and `not_minindirectionally_without_hypertangent`.
-/

public section

open Filter Set
open scoped Topology Pointwise InnerProductSpace

namespace Papers.arxiv_2511_16336

/-! ### 1. Horizon Qualification and Limiting Subdifferential Sum Rule -/

section HorizonQualification

private lemma frechetSubdiff_congr_nhds_imp {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → EReal} {xBar : E} (hfg : f =ᶠ[nhds xBar] g)
    {ξ : E →L[ℝ] ℝ} (hξ : ξ ∈ VariationalAnalysis.frechetSubdiff f xBar) :
    ξ ∈ VariationalAnalysis.frechetSubdiff g xBar := by
  rw [VariationalAnalysis.mem_frechetSubdiff_iff_exists_pos] at hξ ⊢
  have hx_eq : f xBar = g xBar := Filter.EventuallyEq.eq_of_nhds hfg
  refine ⟨hx_eq ▸ hξ.1, hx_eq ▸ hξ.2.1, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := hξ.2.2 ε hε
  obtain ⟨r, hr, hr_eq⟩ := Metric.mem_nhds_iff.1 hfg
  refine ⟨min δ r, lt_min hδ hr, fun y hy ↦ ?_⟩
  have hy_eq : f y = g y := hr_eq (Metric.mem_ball.2 (by
    rw [dist_eq_norm]; exact hy.trans_le (min_le_right _ _)))
  rw [← hx_eq, ← hy_eq]
  exact hball y (hy.trans_le (min_le_left _ _))

private lemma frechetSubdiff_congr_nhds {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → EReal} {xBar : E} (hfg : f =ᶠ[nhds xBar] g) :
    VariationalAnalysis.frechetSubdiff f xBar = VariationalAnalysis.frechetSubdiff g xBar :=
  le_antisymm (fun _ ↦ frechetSubdiff_congr_nhds_imp hfg)
    (fun _ ↦ frechetSubdiff_congr_nhds_imp hfg.symm)

private lemma horizonSubdiff_congr_nhds_imp {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → EReal} {xBar : E} (hfg : f =ᶠ[nhds xBar] g)
    {ξ : E →L[ℝ] ℝ} (hξ : ξ ∈ VariationalAnalysis.horizonSubdiff f xBar) :
    ξ ∈ VariationalAnalysis.horizonSubdiff g xBar := by
  rw [VariationalAnalysis.mem_horizonSubdiff_iff] at hξ ⊢
  rcases hξ with ⟨hbot, htop, u, η, t, ht_pos, ht0, hmem, hu, hval, hlim⟩
  have hx_eq : f xBar = g xBar := Filter.EventuallyEq.eq_of_nhds hfg
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (eventually_eventually_nhds.2 hfg))
  refine ⟨hx_eq ▸ hbot, hx_eq ▸ htop, fun n ↦ u (n + N), fun n ↦ η (n + N),
    fun n ↦ t (n + N), fun n ↦ ht_pos (n + N), ht0.comp (tendsto_add_atTop_nat N),
    fun n ↦ ?_, hu.comp (tendsto_add_atTop_nat N), ?_, hlim.comp (tendsto_add_atTop_nat N)⟩
  · rw [← frechetSubdiff_congr_nhds (hN (n + N) (Nat.le_add_left N n))]
    exact hmem (n + N)
  · rw [hx_eq] at hval
    refine (hval.comp (tendsto_add_atTop_nat N)).congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Filter.EventuallyEq.eq_of_nhds (hN (n + N) (Nat.le_add_left N n))]

private lemma horizonSubdiff_congr_nhds {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → EReal} {xBar : E} (hfg : f =ᶠ[nhds xBar] g) :
    VariationalAnalysis.horizonSubdiff f xBar = VariationalAnalysis.horizonSubdiff g xBar :=
  le_antisymm (fun _ ↦ horizonSubdiff_congr_nhds_imp hfg)
    (fun _ ↦ horizonSubdiff_congr_nhds_imp hfg.symm)

private lemma innerHorizonSubdiff_congr_nhds {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f g : H → EReal} {xBar : H} (hfg : f =ᶠ[nhds xBar] g) :
    VariationalAnalysis.innerHorizonSubdiff f xBar =
      VariationalAnalysis.innerHorizonSubdiff g xBar := by
  ext v
  simp only [VariationalAnalysis.mem_innerHorizonSubdiff_iff, horizonSubdiff_congr_nhds hfg]

/-- Primal horizon (singular) subdifferential qualification condition
`\eqref{eq:qualification_condition}` for a finite family `f : ι → H → EReal` at `xBar : H`. -/
def HasHorizonQualification {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype ι] (f : ι → H → EReal) (xBar : H) : Prop :=
  ∀ v : ι → H, (∀ i, v i ∈ VariationalAnalysis.innerHorizonSubdiff (f i) xBar) →
    ∑ i, v i = 0 → ∀ i, v i = 0

/-- Definitional unfolding of `HasHorizonQualification`. -/
theorem hasHorizonQualification_def {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype ι] (f : ι → H → EReal) (xBar : H) :
    HasHorizonQualification f xBar ↔
      ∀ v : ι → H, (∀ i, v i ∈ VariationalAnalysis.innerHorizonSubdiff (f i) xBar) →
        ∑ i, v i = 0 → ∀ i, v i = 0 := Iff.rfl

/-- Logical characterization of `HasHorizonQualification`. -/
@[simp, grind =]
theorem hasHorizonQualification_iff {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype ι] {f : ι → H → EReal} {xBar : H} :
    HasHorizonQualification f xBar ↔
      ∀ v : ι → H, (∀ i, v i ∈ VariationalAnalysis.innerHorizonSubdiff (f i) xBar) →
        ∑ i, v i = 0 → ∀ i, v i = 0 := Iff.rfl

/-- Dual horizon (singular) subdifferential qualification condition
`\eqref{eq:qualification_condition}` for a finite family `f : ι → E → EReal` at `xBar : E`. -/
def HasDualHorizonQualification {E ι : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] (f : ι → E → EReal) (xBar : E) : Prop :=
  ∀ ξ : ι → E →L[ℝ] ℝ, (∀ i, ξ i ∈ VariationalAnalysis.horizonSubdiff (f i) xBar) →
    ∑ i, ξ i = 0 → ∀ i, ξ i = 0

/-- Definitional unfolding of `HasDualHorizonQualification`. -/
theorem hasDualHorizonQualification_def {E ι : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ι] (f : ι → E → EReal) (xBar : E) :
    HasDualHorizonQualification f xBar ↔
      ∀ ξ : ι → E →L[ℝ] ℝ, (∀ i, ξ i ∈ VariationalAnalysis.horizonSubdiff (f i) xBar) →
        ∑ i, ξ i = 0 → ∀ i, ξ i = 0 := Iff.rfl

/-- Logical characterization of `HasDualHorizonQualification`. -/
@[simp, grind =]
theorem hasDualHorizonQualification_iff {E ι : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ι] {f : ι → E → EReal} {xBar : E} :
    HasDualHorizonQualification f xBar ↔
      ∀ ξ : ι → E →L[ℝ] ℝ, (∀ i, ξ i ∈ VariationalAnalysis.horizonSubdiff (f i) xBar) →
        ∑ i, ξ i = 0 → ∀ i, ξ i = 0 := Iff.rfl

/-- In finite dimensions, the primal horizon subdifferential of a locally Lipschitz real-valued
function coerced to `EReal` reduces to `{0}`. -/
theorem innerHorizonSubdiff_coe_eq_singleton_zero_of_isLocallyLipschitzAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {g : H → ℝ} {xBar : H} (hg : VariationalAnalysis.IsLocallyLipschitzAt g xBar) :
    VariationalAnalysis.innerHorizonSubdiff (fun x ↦ (g x : EReal)) xBar = {0} := by
  ext v
  rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff,
    VariationalAnalysis.horizonSubdiff_coe_eq_singleton_zero_of_isLocallyLipschitzAt hg,
    Set.mem_singleton_iff, Set.mem_singleton_iff]
  simpa [map_zero] using (innerSL_inj (𝕜 := ℝ) (x := v) (y := (0 : H)))

/-- In finite dimensions, if all functions `f l` except possibly `f l₀` agree on a neighborhood
of `xBar` with locally Lipschitz real-valued functions, then `HasHorizonQualification f xBar`
holds. -/
theorem hasHorizonQualification_of_isLocallyLipschitzAt
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [Fintype ι] (l₀ : ι) {f : ι → H → EReal} {xBar : H}
    (hf_lip : ∀ l ≠ l₀, ∃ g : H → ℝ,
      VariationalAnalysis.IsLocallyLipschitzAt g xBar ∧
        ∀ᶠ z in nhds xBar, f l z = (g z : EReal)) :
    HasHorizonQualification f xBar := by
  classical
  intro v hv hsum
  have hv_other : ∀ l ≠ l₀, v l = 0 := by
    intro l hl
    obtain ⟨g, hg_lip, hg_eq⟩ := hf_lip l hl
    have hvl := hv l
    rw [innerHorizonSubdiff_congr_nhds hg_eq,
      innerHorizonSubdiff_coe_eq_singleton_zero_of_isLocallyLipschitzAt hg_lip,
      Set.mem_singleton_iff] at hvl
    exact hvl
  have hvl₀ : v l₀ = 0 := by
    rw [← Finset.add_sum_erase Finset.univ v (Finset.mem_univ l₀),
      Finset.sum_eq_zero fun l hl ↦ hv_other l (Finset.ne_of_mem_erase hl), add_zero] at hsum
    exact hsum
  intro i
  by_cases hi : i = l₀
  · exact hi ▸ hvl₀
  · exact hv_other i hi

private lemma zero_mem_innerHorizonSubdiff_of_isLocallyLowerSemicontinuousAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {f : H → EReal} {xBar : H} (hf : VariationalAnalysis.IsLocallyLowerSemicontinuousAt f xBar) :
    (0 : H) ∈ VariationalAnalysis.innerHorizonSubdiff f xBar := by
  rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff_prodLp_mem_innerLimitingNormalCone_epigraph
    hf]
  refine VariationalAnalysis.innerFrechetNormalCone_subset_innerLimitingNormalCone _ _ ?_
  have hzero : WithLp.toLp 2 ((0 : H), (0 : ℝ)) = (0 : WithLp 2 (H × ℝ)) := rfl
  rw [hzero, VariationalAnalysis.zero_mem_innerFrechetNormalCone_iff, Set.mem_preimage,
    VariationalAnalysis.mem_epigraph_iff]
  simpa using (EReal.coe_toReal hf.ne_top hf.ne_bot).symm.le

private lemma isLocallyLowerSemicontinuousAt_add {H : Type*} [NormedAddCommGroup H]
    {f₁ f₂ : H → EReal} {xBar : H}
    (hf₁ : VariationalAnalysis.IsLocallyLowerSemicontinuousAt f₁ xBar)
    (hf₂ : VariationalAnalysis.IsLocallyLowerSemicontinuousAt f₂ xBar) :
    VariationalAnalysis.IsLocallyLowerSemicontinuousAt (fun z ↦ f₁ z + f₂ z) xBar := by
  have hbot₁ := hf₁.ne_bot
  have htop₁ := hf₁.ne_top
  have hbot₂ := hf₂.ne_bot
  have htop₂ := hf₂.ne_top
  have hbot_sum : f₁ xBar + f₂ xBar ≠ ⊥ := EReal.add_ne_bot_iff.2 ⟨hbot₁, hbot₂⟩
  have htop_sum : f₁ xBar + f₂ xBar ≠ ⊤ := EReal.add_ne_top htop₁ htop₂
  have htoReal_sum : (f₁ xBar + f₂ xBar).toReal = (f₁ xBar).toReal + (f₂ xBar).toReal :=
    EReal.toReal_add htop₁ hbot₁ htop₂ hbot₂
  obtain ⟨_, _, ε₁, hε₁, hcl₁⟩ := VariationalAnalysis.isLocallyLowerSemicontinuousAt_iff.1 hf₁
  obtain ⟨_, _, ε₂, hε₂, hcl₂⟩ := VariationalAnalysis.isLocallyLowerSemicontinuousAt_iff.1 hf₂
  have hlsc₁ : ∀ᶠ v in nhds xBar, (((f₁ xBar).toReal - ε₂ / 4 : ℝ) : EReal) < f₁ v := by
    have hlt : (((f₁ xBar).toReal - ε₂ / 4 : ℝ) : EReal) < ((f₁ xBar).toReal : EReal) :=
      EReal.coe_lt_coe_iff.2 (by linarith)
    rw [EReal.coe_toReal htop₁ hbot₁] at hlt
    exact hf₁.lowerSemicontinuousAt _ hlt
  have hlsc₂ : ∀ᶠ v in nhds xBar, (((f₂ xBar).toReal - ε₁ / 4 : ℝ) : EReal) < f₂ v := by
    have hlt : (((f₂ xBar).toReal - ε₁ / 4 : ℝ) : EReal) < ((f₂ xBar).toReal : EReal) :=
      EReal.coe_lt_coe_iff.2 (by linarith)
    rw [EReal.coe_toReal htop₂ hbot₂] at hlt
    exact hf₂.lowerSemicontinuousAt _ hlt
  obtain ⟨r₁, hr₁, hr₁_lb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hlsc₁
  obtain ⟨r₂, hr₂, hr₂_lb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hlsc₂
  let ε : ℝ := min (min r₁ r₂) (min (ε₁ / 4) (ε₂ / 4))
  have hε : 0 < ε := lt_min (lt_min hr₁ hr₂) (lt_min (by positivity) (by positivity))
  have hε_r₁ : ε ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hε_r₂ : ε ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hε_ε₁ : ε ≤ ε₁ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_ε₂ : ε ≤ ε₂ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  refine VariationalAnalysis.isLocallyLowerSemicontinuousAt_iff.2
    ⟨hbot_sum, htop_sum, ε, hε, fun α hα ↦ isSeqClosed_iff_isClosed.1 fun u vBar hu hu_lim ↦ ?_⟩
  have hvBar_norm : ‖vBar - xBar‖ ≤ ε := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using Metric.isClosed_closedBall.mem_of_tendsto
      hu_lim (Eventually.of_forall fun n ↦
        Metric.mem_closedBall.2 (by simpa [dist_eq_norm] using (hu n).1))
  have hu_r₁ : ∀ n, (((f₁ xBar).toReal - ε₂ / 4 : ℝ) : EReal) < f₁ (u n) := fun n ↦
    hr₁_lb (Metric.mem_closedBall.2 (by rw [dist_eq_norm]; exact (hu n).1.trans hε_r₁))
  have hu_r₂ : ∀ n, (((f₂ xBar).toReal - ε₁ / 4 : ℝ) : EReal) < f₂ (u n) := fun n ↦
    hr₂_lb (Metric.mem_closedBall.2 (by rw [dist_eq_norm]; exact (hu n).1.trans hε_r₂))
  have hu₁_ne_bot : ∀ n, f₁ (u n) ≠ ⊥ := fun n ↦ ne_bot_of_gt (hu_r₁ n)
  have hu₂_ne_bot : ∀ n, f₂ (u n) ≠ ⊥ := fun n ↦ ne_bot_of_gt (hu_r₂ n)
  have hu₁_ne_top : ∀ n, f₁ (u n) ≠ ⊤ := fun n htop ↦ by
    have hsum_top : f₁ (u n) + f₂ (u n) = ⊤ :=
      EReal.add_eq_top_iff.2 (Or.inl ⟨htop, hu₂_ne_bot n⟩)
    exact (EReal.coe_lt_top α).not_ge (hsum_top ▸ (hu n).2)
  have hu₂_ne_top : ∀ n, f₂ (u n) ≠ ⊤ := fun n htop ↦ by
    have hsum_top : f₁ (u n) + f₂ (u n) = ⊤ :=
      EReal.add_eq_top_iff.2 (Or.inr ⟨hu₁_ne_bot n, htop⟩)
    exact (EReal.coe_lt_top α).not_ge (hsum_top ▸ (hu n).2)
  let a₁ : ℕ → ℝ := fun n ↦ (f₁ (u n)).toReal
  let a₂ : ℕ → ℝ := fun n ↦ (f₂ (u n)).toReal
  have ha₁_lb : ∀ n, (f₁ xBar).toReal - ε₂ / 4 ≤ a₁ n := fun n ↦ by
    have hlt := hu_r₁ n
    rw [← EReal.coe_toReal (hu₁_ne_top n) (hu₁_ne_bot n), EReal.coe_lt_coe_iff] at hlt
    exact hlt.le
  have ha₂_lb : ∀ n, (f₂ xBar).toReal - ε₁ / 4 ≤ a₂ n := fun n ↦ by
    have hlt := hu_r₂ n
    rw [← EReal.coe_toReal (hu₂_ne_top n) (hu₂_ne_bot n), EReal.coe_lt_coe_iff] at hlt
    exact hlt.le
  have ha_sum : ∀ n, a₁ n + a₂ n ≤ α := fun n ↦ by
    have hle := (hu n).2
    rw [← EReal.coe_toReal (hu₁_ne_top n) (hu₁_ne_bot n),
      ← EReal.coe_toReal (hu₂_ne_top n) (hu₂_ne_bot n), ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hle
    exact hle
  let K₁ : Set ℝ := Set.Icc ((f₁ xBar).toReal - ε₂ / 4) ((f₁ xBar).toReal + ε₁ / 2)
  let K₂ : Set ℝ := Set.Icc ((f₂ xBar).toReal - ε₁ / 4) ((f₂ xBar).toReal + ε₂ / 2)
  have ha_mem : ∀ n, (a₁ n, a₂ n) ∈ K₁ ×ˢ K₂ := fun n ↦ by
    refine ⟨⟨ha₁_lb n, ?_⟩, ⟨ha₂_lb n, ?_⟩⟩
    · linarith [ha_sum n, ha₂_lb n, htoReal_sum]
    · linarith [ha_sum n, ha₁_lb n, htoReal_sum]
  obtain ⟨⟨c₁, c₂⟩, ⟨hc₁K, hc₂K⟩, φ, hφ, hlim⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq ha_mem
  have hc₁ : Tendsto (a₁ ∘ φ) atTop (nhds c₁) := (continuous_fst.tendsto _).comp hlim
  have hc₂ : Tendsto (a₂ ∘ φ) atTop (nhds c₂) := (continuous_snd.tendsto _).comp hlim
  have hc_sum : c₁ + c₂ ≤ α :=
    le_of_tendsto (hc₁.add hc₂) (Eventually.of_forall fun n ↦ ha_sum (φ n))
  have hf₁_le : f₁ vBar ≤ (c₁ : EReal) := by
    have hδ_le : ∀ δ : ℝ, 0 < δ → δ ≤ ε₁ / 2 → f₁ vBar ≤ ((c₁ + δ : ℝ) : EReal) := by
      intro δ hδ hδε
      have hbd : c₁ + δ ≤ (f₁ xBar).toReal + ε₁ := by linarith [hc₁K.2]
      have hev : ∀ᶠ n in atTop,
          u (φ n) ∈ {v : H | ‖v - xBar‖ ≤ ε₁ ∧ f₁ v ≤ ((c₁ + δ : ℝ) : EReal)} := by
        filter_upwards [hc₁.eventually (Iio_mem_nhds (lt_add_of_pos_right c₁ hδ))] with n hn
        refine ⟨(hu (φ n)).1.trans (hε_ε₁.trans (by linarith)), ?_⟩
        rw [← EReal.coe_toReal (hu₁_ne_top (φ n)) (hu₁_ne_bot (φ n)), EReal.coe_le_coe_iff]
        exact hn.le
      exact ((hcl₁ (c₁ + δ) hbd).mem_of_tendsto (hu_lim.comp hφ.tendsto_atTop) hev).2
    cases hf₁v : f₁ vBar with
    | bot => exact bot_le
    | top =>
      have htop_le := hδ_le (ε₁ / 2) (half_pos hε₁) le_rfl
      rw [hf₁v] at htop_le
      exact False.elim ((EReal.coe_lt_top (c₁ + ε₁ / 2)).not_ge htop_le)
    | coe b =>
      rw [EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hle := hδ_le (min δ (ε₁ / 2)) (lt_min hδ (half_pos hε₁)) (min_le_right _ _)
      rw [hf₁v, EReal.coe_le_coe_iff] at hle
      linarith [min_le_left δ (ε₁ / 2)]
  have hf₂_le : f₂ vBar ≤ (c₂ : EReal) := by
    have hδ_le : ∀ δ : ℝ, 0 < δ → δ ≤ ε₂ / 2 → f₂ vBar ≤ ((c₂ + δ : ℝ) : EReal) := by
      intro δ hδ hδε
      have hbd : c₂ + δ ≤ (f₂ xBar).toReal + ε₂ := by linarith [hc₂K.2]
      have hev : ∀ᶠ n in atTop,
          u (φ n) ∈ {v : H | ‖v - xBar‖ ≤ ε₂ ∧ f₂ v ≤ ((c₂ + δ : ℝ) : EReal)} := by
        filter_upwards [hc₂.eventually (Iio_mem_nhds (lt_add_of_pos_right c₂ hδ))] with n hn
        refine ⟨(hu (φ n)).1.trans (hε_ε₂.trans (by linarith)), ?_⟩
        rw [← EReal.coe_toReal (hu₂_ne_top (φ n)) (hu₂_ne_bot (φ n)), EReal.coe_le_coe_iff]
        exact hn.le
      exact ((hcl₂ (c₂ + δ) hbd).mem_of_tendsto (hu_lim.comp hφ.tendsto_atTop) hev).2
    cases hf₂v : f₂ vBar with
    | bot => exact bot_le
    | top =>
      have htop_le := hδ_le (ε₂ / 2) (half_pos hε₂) le_rfl
      rw [hf₂v] at htop_le
      exact False.elim ((EReal.coe_lt_top (c₂ + ε₂ / 2)).not_ge htop_le)
    | coe b =>
      rw [EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hle := hδ_le (min δ (ε₂ / 2)) (lt_min hδ (half_pos hε₂)) (min_le_right _ _)
      rw [hf₂v, EReal.coe_le_coe_iff] at hle
      linarith [min_le_left δ (ε₂ / 2)]
  refine ⟨hvBar_norm, (add_le_add hf₁_le hf₂_le).trans ?_⟩
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  exact hc_sum

private lemma mem_finset_sum_set {H ι : Type*} [AddCommMonoid H]
    (s : Finset ι) (S : ι → Set H) {w : H} (hw : w ∈ ∑ i ∈ s, S i) :
    ∃ u : ι → H, (∀ i ∈ s, u i ∈ S i) ∧ ∑ i ∈ s, u i = w := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty =>
    rw [Finset.sum_empty, Set.mem_zero] at hw
    exact ⟨fun _ ↦ 0, fun _ h ↦ absurd h (Finset.notMem_empty _), by simp [hw]⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Set.mem_add] at hw
    rcases hw with ⟨x, hx, y, hy, rfl⟩
    obtain ⟨u, hu, hu_sum⟩ := ih hy
    refine ⟨fun i ↦ if i = a then x else u i, fun i hi ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.1 hi with rfl | his
      · simpa using hx
      · have hne : i ≠ a := fun h ↦ ha (h ▸ his)
        simpa [hne] using hu i his
    · rw [Finset.sum_insert ha, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      congr 1
      rw [← hu_sum]
      refine Finset.sum_congr rfl fun i his ↦ ?_
      have hne : i ≠ a := fun h ↦ ha (h ▸ his)
      simp [hne]

private lemma finset_sum_mem_set {H ι : Type*} [AddCommMonoid H]
    (s : Finset ι) (S : ι → Set H) {u : ι → H} (hu : ∀ i ∈ s, u i ∈ S i) :
    ∑ i ∈ s, u i ∈ ∑ i ∈ s, S i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact Set.add_mem_add (hu a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

private lemma finset_sum_subdiff_induction
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (s : Finset ι) {f : ι → H → EReal} {xBar : H}
    (hf : ∀ i ∈ s, VariationalAnalysis.IsLocallyLowerSemicontinuousAt (f i) xBar)
    (hqual : ∀ v : ι → H,
      (∀ i ∈ s, v i ∈ VariationalAnalysis.innerHorizonSubdiff (f i) xBar) →
      ∑ i ∈ s, v i = 0 → ∀ i ∈ s, v i = 0) :
    VariationalAnalysis.IsLocallyLowerSemicontinuousAt (fun z ↦ ∑ i ∈ s, f i z) xBar ∧
      VariationalAnalysis.innerLimitingSubdiff (fun z ↦ ∑ i ∈ s, f i z) xBar ⊆
        ∑ i ∈ s, VariationalAnalysis.innerLimitingSubdiff (f i) xBar ∧
      VariationalAnalysis.innerHorizonSubdiff (fun z ↦ ∑ i ∈ s, f i z) xBar ⊆
        ∑ i ∈ s, VariationalAnalysis.innerHorizonSubdiff (f i) xBar := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hconst_lsc :
        VariationalAnalysis.IsLocallyLowerSemicontinuousAt (fun _ : H ↦ (0 : EReal)) xBar :=
      continuous_const.lowerSemicontinuous.isLocallyLowerSemicontinuousAt
        (EReal.coe_ne_bot 0) (EReal.coe_ne_top 0)
    have hconst_lip : VariationalAnalysis.IsLocallyLipschitzAt (fun _ : H ↦ (0 : ℝ)) xBar :=
      VariationalAnalysis.isLocallyLipschitzAt_iff.2
        ⟨0, VariationalAnalysis.isLocallyLipschitzWithAt_iff.2
          ⟨le_rfl, Set.univ, univ_mem, fun _ _ _ _ ↦ by simp⟩⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa using hconst_lsc
    · intro v hv
      simp only [Finset.sum_empty] at hv ⊢
      rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff,
        show (fun _ : H ↦ (0 : EReal)) = (fun _ : H ↦ ((0 : ℝ) : EReal)) from rfl,
        VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
          (contDiffAt_const (c := (0 : ℝ))),
        Set.mem_singleton_iff] at hv
      have hfd : fderiv ℝ (fun _ : H ↦ (0 : ℝ)) xBar = 0 := by simp
      rw [hfd] at hv
      have hv0 : v = 0 := (innerSL_inj (𝕜 := ℝ)).1 (by simpa [map_zero] using hv)
      simp [hv0]
    · intro v hv
      simp only [Finset.sum_empty] at hv ⊢
      rw [show (fun _ : H ↦ (0 : EReal)) = (fun _ : H ↦ ((0 : ℝ) : EReal)) from rfl,
        innerHorizonSubdiff_coe_eq_singleton_zero_of_isLocallyLipschitzAt hconst_lip,
        Set.mem_singleton_iff] at hv
      simp [hv]
  | @insert a s ha ih =>
    have hfa : VariationalAnalysis.IsLocallyLowerSemicontinuousAt (f a) xBar :=
      hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, VariationalAnalysis.IsLocallyLowerSemicontinuousAt (f i) xBar :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hquals : ∀ v : ι → H,
        (∀ i ∈ s, v i ∈ VariationalAnalysis.innerHorizonSubdiff (f i) xBar) →
        ∑ i ∈ s, v i = 0 → ∀ i ∈ s, v i = 0 := by
      intro v hv hsum i hi
      let v' : ι → H := fun j ↦ if j ∈ s then v j else 0
      have hv' : ∀ j ∈ insert a s, v' j ∈ VariationalAnalysis.innerHorizonSubdiff (f j) xBar := by
        intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hjs
        · simp only [v', ha, ↓reduceIte]
          exact zero_mem_innerHorizonSubdiff_of_isLocallyLowerSemicontinuousAt hfa
        · simp only [v', hjs, ↓reduceIte]
          exact hv j hjs
      have hsum' : ∑ j ∈ insert a s, v' j = 0 := by
        rw [Finset.sum_insert ha]
        simp only [v', ha, ↓reduceIte, zero_add]
        rw [← hsum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [hj]
      have hzero := hqual v' hv' hsum' i (Finset.mem_insert_of_mem hi)
      simpa [v', hi] using hzero
    obtain ⟨hlsc_s, hlim_s, hhor_s⟩ := ih hfs hquals
    have hcq : VariationalAnalysis.innerHorizonSubdiff (f a) xBar ∩
        (-VariationalAnalysis.innerHorizonSubdiff (fun z ↦ ∑ i ∈ s, f i z) xBar) ⊆ {0} := by
      rintro w ⟨hwa, hws⟩
      rw [Set.mem_neg] at hws
      obtain ⟨u, hu, hu_sum⟩ := mem_finset_sum_set s
        (fun i ↦ VariationalAnalysis.innerHorizonSubdiff (f i) xBar) (hhor_s hws)
      let v : ι → H := fun i ↦ if i = a then w else if i ∈ s then u i else 0
      have hv : ∀ i ∈ insert a s, v i ∈ VariationalAnalysis.innerHorizonSubdiff (f i) xBar := by
        intro i hi
        rcases Finset.mem_insert.1 hi with rfl | his
        · simpa [v] using hwa
        · have hne : i ≠ a := fun h ↦ ha (h ▸ his)
          simpa [v, hne, his] using hu i his
      have hsum : ∑ i ∈ insert a s, v i = 0 := by
        rw [Finset.sum_insert ha]
        simp only [v, ↓reduceIte]
        have hsum_s : ∑ i ∈ s, (if i = a then w else if i ∈ s then u i else 0) = -w := by
          rw [← hu_sum]
          refine Finset.sum_congr rfl fun i his ↦ ?_
          have hne : i ≠ a := fun h ↦ ha (h ▸ his)
          simp [hne, his]
        rw [hsum_s, add_neg_cancel]
      have hw0 : w = 0 := by
        simpa [v] using hqual v hv hsum a (Finset.mem_insert_self a s)
      simp [hw0]
    have hfun_eq : (fun z ↦ ∑ i ∈ insert a s, f i z) = fun z ↦ f a z + ∑ i ∈ s, f i z := by
      funext z
      exact Finset.sum_insert ha
    rw [hfun_eq]
    refine ⟨isLocallyLowerSemicontinuousAt_add hfa hlsc_s, ?_, ?_⟩
    · refine (VariationalAnalysis.innerLimitingSubdiff_add_subset_of_horizon
        hfa hlsc_s hcq).trans ?_
      rw [Finset.sum_insert ha]
      exact Set.add_subset_add_left hlim_s
    · refine (VariationalAnalysis.innerHorizonSubdiff_add_subset_of_horizon
        hfa hlsc_s hcq).trans ?_
      rw [Finset.sum_insert ha]
      exact Set.add_subset_add_left hhor_s

/-- **Proposition `\ref{cor:subgradients_sum}` (full primal limiting subdifferential sum rule
under singular-subdifferential qualification)**: for an arbitrary finite family of functions
`f : ι → H → EReal` locally lower semicontinuous at `xBar` satisfying `HasHorizonQualification`,
`innerLimitingSubdiff (∑ i, f i) xBar ⊆ ∑ i, innerLimitingSubdiff (f i) xBar`. -/
theorem innerLimitingSubdiff_sum_ereal_subset_of_hasHorizonQualification
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [Fintype ι] {f : ι → H → EReal} {xBar : H}
    (hf : ∀ i : ι, VariationalAnalysis.IsLocallyLowerSemicontinuousAt (f i) xBar)
    (hqual : HasHorizonQualification f xBar) :
    VariationalAnalysis.innerLimitingSubdiff (fun z ↦ ∑ i : ι, f i z) xBar ⊆
      ∑ i : ι, VariationalAnalysis.innerLimitingSubdiff (f i) xBar :=
  (finset_sum_subdiff_induction Finset.univ (fun i _ ↦ hf i)
    (fun v hv hsum i _ ↦ hqual v (fun j ↦ hv j (Finset.mem_univ j)) hsum i)).2.1

/-- **Proposition `\ref{cor:subgradients_sum}` (full primal horizon subdifferential sum rule
under singular-subdifferential qualification)**: for an arbitrary finite family of functions
`f : ι → H → EReal` locally lower semicontinuous at `xBar` satisfying `HasHorizonQualification`,
`innerHorizonSubdiff (∑ i, f i) xBar ⊆ ∑ i, innerHorizonSubdiff (f i) xBar`. -/
theorem innerHorizonSubdiff_sum_ereal_subset_of_hasHorizonQualification
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [Fintype ι] {f : ι → H → EReal} {xBar : H}
    (hf : ∀ i : ι, VariationalAnalysis.IsLocallyLowerSemicontinuousAt (f i) xBar)
    (hqual : HasHorizonQualification f xBar) :
    VariationalAnalysis.innerHorizonSubdiff (fun z ↦ ∑ i : ι, f i z) xBar ⊆
      ∑ i : ι, VariationalAnalysis.innerHorizonSubdiff (f i) xBar :=
  (finset_sum_subdiff_induction Finset.univ (fun i _ ↦ hf i)
    (fun v hv hsum i _ ↦ hqual v (fun j ↦ hv j (Finset.mem_univ j)) hsum i)).2.2

/-- **Proposition `\ref{cor:subgradients_sum}` (full dual limiting subdifferential sum rule
under singular-subdifferential qualification)**: for an arbitrary finite family of functions
`f : ι → H → EReal` locally lower semicontinuous at `xBar` satisfying
`HasDualHorizonQualification`, `limitingSubdiff (∑ i, f i) xBar ⊆ ∑ i,
  limitingSubdiff (f i) xBar`. -/
theorem limitingSubdiff_sum_ereal_subset_of_hasDualHorizonQualification
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [Fintype ι] {f : ι → H → EReal} {xBar : H}
    (hf : ∀ i : ι, VariationalAnalysis.IsLocallyLowerSemicontinuousAt (f i) xBar)
    (hqual : HasDualHorizonQualification f xBar) :
    VariationalAnalysis.limitingSubdiff (fun z ↦ ∑ i : ι, f i z) xBar ⊆
      ∑ i : ι, VariationalAnalysis.limitingSubdiff (f i) xBar := by
  have hdual : ∀ v : H, innerSL ℝ v = (InnerProductSpace.toDual ℝ H v : H →L[ℝ] ℝ) := fun v ↦ by
    ext y
    simp [InnerProductSpace.toDual_apply_apply]
  have hqual_primal : HasHorizonQualification f xBar := by
    intro v hv hsum
    have hξ : ∀ i, innerSL ℝ (v i) ∈ VariationalAnalysis.horizonSubdiff (f i) xBar :=
      fun i ↦ VariationalAnalysis.mem_innerHorizonSubdiff_iff.1 (hv i)
    have hξ_sum : ∑ i, innerSL ℝ (v i) = 0 := by
      rw [← map_sum, hsum, map_zero]
    have h0 := hqual (fun i ↦ innerSL ℝ (v i)) hξ hξ_sum
    intro i
    exact (innerSL_inj (𝕜 := ℝ)).1 (by simpa [map_zero] using h0 i)
  intro ξ hξ
  let v : H := (InnerProductSpace.toDual ℝ H).symm ξ
  have hv_eq : innerSL ℝ v = ξ := by
    rw [hdual v]
    exact (InnerProductSpace.toDual ℝ H).apply_symm_apply ξ
  have hv_mem : v ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ ∑ i : ι, f i z) xBar := by
    rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff, hv_eq]
    exact hξ
  obtain ⟨u, hu, hu_sum⟩ := mem_finset_sum_set Finset.univ
    (fun i ↦ VariationalAnalysis.innerLimitingSubdiff (f i) xBar)
    (innerLimitingSubdiff_sum_ereal_subset_of_hasHorizonQualification hf hqual_primal hv_mem)
  have hη_mem : ∀ i ∈ Finset.univ,
      innerSL ℝ (u i) ∈ VariationalAnalysis.limitingSubdiff (f i) xBar := fun i _ ↦
    VariationalAnalysis.mem_innerLimitingSubdiff_iff.1 (hu i (Finset.mem_univ i))
  have hη_sum : ∑ i : ι, innerSL ℝ (u i) = ξ := by
    rw [← map_sum, hu_sum, hv_eq]
  rw [← hη_sum]
  exact finset_sum_mem_set Finset.univ (fun i ↦ VariationalAnalysis.limitingSubdiff (f i) xBar)
    hη_mem

/-- **Non-vacuity witness for the full horizon-qualification sum rule**: for two copies of the
non-Lipschitz cube root `VariationalAnalysis.realCbrt` at `0`, neither summand is locally
Lipschitz at `0`, yet both are locally lower semicontinuous and satisfy
`HasHorizonQualification` (since `innerHorizonSubdiff realCbrt 0 ⊆ Set.Ici 0`), so
`innerLimitingSubdiff_sum_ereal_subset_of_hasHorizonQualification` applies beyond the all-but-one
locally Lipschitz regime. -/
theorem exists_nontrivial_horizonQualification_sum_rule_witness :
    let f : Fin 2 → ℝ → EReal := fun _ x ↦ (VariationalAnalysis.realCbrt x : EReal)
    (∀ i : Fin 2, VariationalAnalysis.IsLocallyLowerSemicontinuousAt (f i) 0) ∧
    (∀ _i : Fin 2, ¬ VariationalAnalysis.IsLocallyLipschitzAt VariationalAnalysis.realCbrt 0) ∧
    HasHorizonQualification f 0 := by
  let f : Fin 2 → ℝ → EReal := fun _ x ↦ (VariationalAnalysis.realCbrt x : EReal)
  have hlsc : VariationalAnalysis.IsLocallyLowerSemicontinuousAt
      (fun x : ℝ ↦ (VariationalAnalysis.realCbrt x : EReal)) 0 :=
    (EReal.continuous_coe_iff.2 VariationalAnalysis.continuous_realCbrt).lowerSemicontinuous
      |>.isLocallyLowerSemicontinuousAt (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
  have hhor_nonneg : ∀ w ∈ VariationalAnalysis.innerHorizonSubdiff
      (fun x : ℝ ↦ (VariationalAnalysis.realCbrt x : EReal)) 0, 0 ≤ w := by
    intro w hw
    obtain ⟨_, _, u, d, t, ht_pos, _, hmem, _, _, htd⟩ :=
      VariationalAnalysis.mem_innerHorizonSubdiff_iff_exists_seq.1 hw
    have hd_nonneg : ∀ n, 0 ≤ d n := by
      intro n
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨_, _, hball⟩ := VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.1 (hmem n)
      obtain ⟨δ, hδ, hδ_ineq⟩ := hball ε hε
      let y : ℝ := u n - δ / 2
      have hy_lt : ‖y - u n‖ < δ := by
        rw [show y - u n = -(δ / 2) by dsimp [y]; ring, Real.norm_eq_abs, abs_neg,
          abs_of_pos (half_pos hδ)]
        exact half_lt_self hδ
      have hfre := EReal.coe_le_coe_iff.1 (hδ_ineq y hy_lt)
      simp only [EReal.toReal_coe] at hfre
      have hy_lt_u : y < u n := by dsimp [y]; linarith
      have hcbrt : VariationalAnalysis.realCbrt y < VariationalAnalysis.realCbrt (u n) :=
        VariationalAnalysis.strictMono_realCbrt hy_lt_u
      have hynorm : ‖y - u n‖ = δ / 2 := by
        rw [show y - u n = -(δ / 2) by dsimp [y]; ring, Real.norm_eq_abs, abs_neg,
          abs_of_pos (half_pos hδ)]
      have hinner : ⟪d n, y - u n⟫_ℝ = -(d n * (δ / 2)) := by
        rw [show ⟪d n, y - u n⟫_ℝ = d n * (y - u n) by simp [mul_comm],
          show y - u n = -(δ / 2) by dsimp [y]; ring]
        ring
      rw [hinner, hynorm] at hfre
      have hneg : 0 < (d n + ε) * (δ / 2) := by linarith
      have hpos : 0 < d n + ε := pos_of_mul_pos_left hneg (half_pos hδ).le
      linarith
    have htd_nonneg : ∀ n, 0 ≤ t n • d n := fun n ↦ by
      rw [smul_eq_mul]
      exact mul_nonneg (ht_pos n).le (hd_nonneg n)
    exact isClosed_Ici.mem_of_tendsto htd (Eventually.of_forall htd_nonneg)
  refine ⟨fun _ ↦ hlsc, fun _ ↦ VariationalAnalysis.not_isLocallyLipschitzAt_realCbrt_zero, ?_⟩
  intro v hv hsum
  have h0 : 0 ≤ v 0 := hhor_nonneg (v 0) (hv 0)
  have h1 : 0 ≤ v 1 := hhor_nonneg (v 1) (hv 1)
  rw [Fin.sum_univ_two] at hsum
  intro i
  fin_cases i <;> dsimp <;> linarith

/-- **Proposition `\ref{cor:subgradients_sum}` (dual extended-real finite sum rule)**: when `f l₀`
is locally lower semicontinuous at `xBar` and all remaining `f l` (`l ≠ l₀`) agree near `xBar`
with locally Lipschitz real-valued functions, `limitingSubdiff (∑ l, f l) xBar` is contained in
`∑ l, limitingSubdiff (f l) xBar`. -/
theorem limitingSubdiff_sum_ereal_subset_of_isLocallyLipschitzAt
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [Fintype ι] (l₀ : ι) {f : ι → H → EReal} {xBar : H}
    (hf₀ : VariationalAnalysis.IsLocallyLowerSemicontinuousAt (f l₀) xBar)
    (hf_lip : ∀ l ≠ l₀, ∃ g : H → ℝ,
      VariationalAnalysis.IsLocallyLipschitzAt g xBar ∧
        ∀ᶠ z in nhds xBar, f l z = (g z : EReal)) :
    VariationalAnalysis.limitingSubdiff (fun z ↦ ∑ l : ι, f l z) xBar ⊆
      ∑ l : ι, VariationalAnalysis.limitingSubdiff (f l) xBar :=
  VariationalAnalysis.limitingSubdiff_sum_ereal_subset l₀ hf₀ hf_lip

/-- **Proposition `\ref{cor:subgradients_sum}` (primal extended-real finite sum rule)**: when `f l₀`
is locally lower semicontinuous at `xBar` and all remaining `f l` (`l ≠ l₀`) agree near `xBar`
with locally Lipschitz real-valued functions, `innerLimitingSubdiff (∑ l, f l) xBar` is contained
in `∑ l, innerLimitingSubdiff (f l) xBar`. -/
theorem innerLimitingSubdiff_sum_ereal_subset_of_isLocallyLipschitzAt
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [Fintype ι] (l₀ : ι) {f : ι → H → EReal} {xBar : H}
    (hf₀ : VariationalAnalysis.IsLocallyLowerSemicontinuousAt (f l₀) xBar)
    (hf_lip : ∀ l ≠ l₀, ∃ g : H → ℝ,
      VariationalAnalysis.IsLocallyLipschitzAt g xBar ∧
        ∀ᶠ z in nhds xBar, f l z = (g z : EReal)) :
    VariationalAnalysis.innerLimitingSubdiff (fun z ↦ ∑ l : ι, f l z) xBar ⊆
      ∑ l : ι, VariationalAnalysis.innerLimitingSubdiff (f l) xBar :=
  VariationalAnalysis.innerLimitingSubdiff_sum_ereal_subset l₀ hf₀ hf_lip

/-- **Proposition `\ref{cor:subgradients_sum}` (finite sum rule for locally Lipschitz real
functions)**: for a finite family `φ : ι → H → ℝ` locally Lipschitz at `xBar`,
`innerLimitingSubdiff (∑ i ∈ s, φ i) xBar ⊆ ∑ i ∈ s, innerLimitingSubdiff (φ i) xBar`. -/
theorem innerLimitingSubdiff_sum_subset_of_isLocallyLipschitzAt
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (s : Finset ι) {φ : ι → H → ℝ} {xBar : H}
    (hφ : ∀ i ∈ s, VariationalAnalysis.IsLocallyLipschitzAt (φ i) xBar) :
    VariationalAnalysis.innerLimitingSubdiff (fun z ↦ ((∑ i ∈ s, φ i z : ℝ) : EReal)) xBar ⊆
      ∑ i ∈ s, VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (φ i z : EReal)) xBar :=
  VariationalAnalysis.innerLimitingSubdiff_sum_subset_of_isLocallyLipschitzAt s hφ

end HorizonQualification

/-! ### 2. Robustness of the Limiting Subdifferential -/

section Robustness

/-- **Proposition `\ref{weakgraph}` (dual sequential graph closedness)**: if
`ω k ∈ limitingSubdiff f (x k)` with `x k → xBar`, `ω k → ωBar`, and
`(f (x k)).toReal → (f xBar).toReal` at a finite-valued point `xBar`, then
`ωBar ∈ limitingSubdiff f xBar`. -/
theorem mem_limitingSubdiff_of_tendsto_attentive
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} {xBar : E} {ωBar : E →L[ℝ] ℝ} {x : ℕ → E} {ω : ℕ → E →L[ℝ] ℝ}
    (hbot : f xBar ≠ ⊥) (htop : f xBar ≠ ⊤)
    (hmem : ∀ k, ω k ∈ VariationalAnalysis.limitingSubdiff f (x k))
    (hx : Tendsto x atTop (nhds xBar))
    (hω : Tendsto ω atTop (nhds ωBar))
    (hval : Tendsto (fun k ↦ (f (x k)).toReal) atTop (nhds (f xBar).toReal)) :
    ωBar ∈ VariationalAnalysis.limitingSubdiff f xBar :=
  VariationalAnalysis.mem_limitingSubdiff_of_tendsto hbot htop hmem hx hval hω

/-- **Proposition `\ref{weakgraph}` (primal sequential graph closedness)**: if
`ω k ∈ innerLimitingSubdiff f (x k)` with `x k → xBar`, `ω k → ωBar`, and
`(f (x k)).toReal → (f xBar).toReal` at a finite-valued point `xBar`, then
`ωBar ∈ innerLimitingSubdiff f xBar`. -/
theorem mem_innerLimitingSubdiff_of_tendsto_attentive
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → EReal} {xBar ωBar : H} {x ω : ℕ → H}
    (hbot : f xBar ≠ ⊥) (htop : f xBar ≠ ⊤)
    (hmem : ∀ k, ω k ∈ VariationalAnalysis.innerLimitingSubdiff f (x k))
    (hx : Tendsto x atTop (nhds xBar))
    (hω : Tendsto ω atTop (nhds ωBar))
    (hval : Tendsto (fun k ↦ (f (x k)).toReal) atTop (nhds (f xBar).toReal)) :
    ωBar ∈ VariationalAnalysis.innerLimitingSubdiff f xBar := by
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff]
  exact mem_limitingSubdiff_of_tendsto_attentive hbot htop
    (fun k ↦ VariationalAnalysis.mem_innerLimitingSubdiff_iff.1 (hmem k))
    hx (((innerSL ℝ).continuous.tendsto ωBar).comp hω) hval

/-- **Proposition `\ref{weakgraph}` (`TendstoAttentively` formulation)**: if
`ω k ∈ innerLimitingSubdiff f (x k)`, `TendstoAttentively f x xBar`, and `ω k → ωBar`, then
`ωBar ∈ innerLimitingSubdiff f xBar`. -/
theorem mem_innerLimitingSubdiff_of_tendstoAttentively
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → EReal} {xBar ωBar : H} {x ω : ℕ → H}
    (hmem : ∀ k, ω k ∈ VariationalAnalysis.innerLimitingSubdiff f (x k))
    (hx : TendstoAttentively f x xBar)
    (hω : Tendsto ω atTop (nhds ωBar)) :
    ωBar ∈ VariationalAnalysis.innerLimitingSubdiff f xBar := by
  rw [tendstoAttentively_iff] at hx
  exact mem_innerLimitingSubdiff_of_tendsto_attentive hx.1 hx.2.1 hmem hx.2.2.1 hω
    ((EReal.tendsto_toReal hx.2.1 hx.1).comp hx.2.2.2)

end Robustness

/-! ### 3. Limiting Subdifferential of the Distance Function -/

section DistanceSubdiff

private lemma norm_le_one_of_mem_innerFrechetSubdiff_infDist
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : Set H} {u w : H}
    (hw : w ∈ VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (Metric.infDist z Ω : EReal)) u) :
    ‖w‖ ≤ 1 := by
  by_cases hw0 : w = 0
  · simp [hw0]
  · have hwnorm : 0 < ‖w‖ := norm_pos_iff.2 hw0
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨_, _, hball⟩ := VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.1 hw
    obtain ⟨δ, hδ, hδ_ineq⟩ := hball ε hε
    let t : ℝ := (δ / 2) / ‖w‖
    have ht : 0 < t := div_pos (half_pos hδ) hwnorm
    let y : H := u + t • w
    have hy_norm : ‖y - u‖ = δ / 2 := by
      rw [show y - u = t • w by dsimp [y]; abel, norm_smul, Real.norm_of_nonneg ht.le]
      dsimp [t]
      exact div_mul_cancel₀ (δ / 2) hwnorm.ne'
    have hfre := EReal.coe_le_coe_iff.1 (hδ_ineq y (hy_norm.symm ▸ half_lt_self hδ))
    rw [EReal.toReal_coe] at hfre
    have hlip : Metric.infDist y Ω ≤ Metric.infDist u Ω + ‖y - u‖ := by
      simpa [dist_eq_norm] using Metric.infDist_le_infDist_add_dist (x := y) (y := u) (s := Ω)
    have hinner : ⟪w, y - u⟫_ℝ = (δ / 2) * ‖w‖ := by
      rw [show y - u = t • w by dsimp [y]; abel, real_inner_smul_right, real_inner_self_eq_norm_sq]
      dsimp [t]
      field_simp [hwnorm.ne']
    rw [hinner, hy_norm] at hfre
    have hmul : (δ / 2) * ‖w‖ ≤ (δ / 2) * (1 + ε) := by linarith
    exact (mul_le_mul_iff_right₀ (half_pos hδ)).1 hmul

private lemma exists_nearest_mem_innerFrechetNormalCone_of_subdiff_infDist
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H]
    {Ω : Set H} (hΩ : IsClosed Ω) (hne : Ω.Nonempty) {xBar u w : H} (hxBar : xBar ∈ Ω)
    (hw : w ∈ VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (Metric.infDist z Ω : EReal)) u) :
    ∃ z ∈ Ω, ‖z - xBar‖ ≤ 2 * ‖u - xBar‖ ∧ w ∈ VariationalAnalysis.innerFrechetNormalCone Ω z := by
  obtain ⟨z, hzΩ, hz_dist, hz_norm⟩ :=
    VariationalAnalysis.exists_mem_innerFrechetNormalCone_of_isClosed hΩ hne u
  have hz_xBar : ‖z - xBar‖ ≤ 2 * ‖u - xBar‖ := by
    have h1 : ‖z - u‖ ≤ ‖u - xBar‖ := by
      rw [norm_sub_rev, hz_dist, ← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem hxBar
    have htri : ‖z - xBar‖ ≤ ‖z - u‖ + ‖u - xBar‖ := norm_sub_le_norm_sub_add_norm_sub z u xBar
    linarith
  refine ⟨z, hzΩ, hz_xBar, ?_⟩
  by_cases huΩ : u ∈ Ω
  · have hd0 : Metric.infDist u Ω = 0 := Metric.infDist_zero_of_mem huΩ
    have hzu : z = u := by
      have h0 : ‖u - z‖ = 0 := by rw [hz_dist, hd0]
      exact (sub_eq_zero.1 (norm_eq_zero.1 h0)).symm
    subst hzu
    rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos]
    refine ⟨hzΩ, fun ε hε ↦ ?_⟩
    obtain ⟨_, _, hball⟩ := VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.1 hw
    obtain ⟨δ, hδ, hδ_ineq⟩ := hball ε hε
    refine ⟨δ, hδ, fun y hyΩ hynorm ↦ ?_⟩
    have hfre := EReal.coe_le_coe_iff.1 (hδ_ineq y hynorm)
    rw [EReal.toReal_coe, hd0, Metric.infDist_zero_of_mem hyΩ] at hfre
    linarith
  · set d : ℝ := Metric.infDist u Ω
    have hd_pos : 0 < d := (hΩ.notMem_iff_infDist_pos hne).1 huΩ
    have hinner_ge : d ≤ ⟪w, u - z⟫_ℝ := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨_, _, hball⟩ := VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.1 hw
      obtain ⟨δ, hδ, hδ_ineq⟩ := hball (ε / d) (div_pos hε hd_pos)
      let t : ℝ := min (1 / 2) (δ / (2 * d))
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ (by positivity))
      have ht_lt_one : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
      let y : H := u + t • (z - u)
      have hy_norm : ‖y - u‖ = t * d := by
        rw [show y - u = t • (z - u) by dsimp [y]; abel, norm_smul,
          Real.norm_of_nonneg ht_pos.le, norm_sub_rev, hz_dist]
      have hy_lt : ‖y - u‖ < δ := by
        rw [hy_norm]
        have hle : t * d ≤ (δ / (2 * d)) * d :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hd_pos.le
        have heq : (δ / (2 * d)) * d = δ / 2 := by field_simp [hd_pos.ne']
        linarith [half_lt_self hδ]
      have hfre := EReal.coe_le_coe_iff.1 (hδ_ineq y hy_lt)
      rw [EReal.toReal_coe] at hfre
      have hy_inf : Metric.infDist y Ω ≤ (1 - t) * d := by
        have hsub : y - z = (1 - t) • (u - z) := by
          dsimp [y]
          module
        calc Metric.infDist y Ω ≤ dist y z := Metric.infDist_le_dist_of_mem hzΩ
          _ = ‖y - z‖ := dist_eq_norm y z
          _ = (1 - t) * d := by
            rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht_lt_one.le), hz_dist]
      have hinner_y : ⟪w, y - u⟫_ℝ = -t * ⟪w, u - z⟫_ℝ := by
        rw [show y - u = (-t) • (u - z) by dsimp [y]; module, real_inner_smul_right]
      rw [hinner_y, hy_norm] at hfre
      have hcancel : (ε / d) * (t * d) = t * ε := by field_simp [hd_pos.ne']
      have hmul : t * d ≤ t * (⟪w, u - z⟫_ℝ + ε) := by linarith
      exact (mul_le_mul_iff_right₀ ht_pos).1 hmul
    have hw_le_one := norm_le_one_of_mem_innerFrechetSubdiff_infDist hw
    have hinner_eq : ⟪w, u - z⟫_ℝ = d := le_antisymm
      ((real_inner_le_norm w (u - z)).trans (by rw [hz_dist]; nlinarith)) hinner_ge
    have hw_eq : w = d⁻¹ • (u - z) := by
      have hsq : ‖w - d⁻¹ • (u - z)‖ ^ 2 ≤ 0 := by
        rw [norm_sub_sq_real, real_inner_smul_right, hinner_eq, norm_smul,
          Real.norm_of_nonneg (inv_pos.2 hd_pos).le, hz_dist]
        have hinv1 : 2 * (d⁻¹ * d) = 2 := by field_simp [hd_pos.ne']
        have hinv2 : (d⁻¹ * d) ^ 2 = 1 := by field_simp [hd_pos.ne']
        nlinarith [(sq_le_one_iff_abs_le_one _).2 (by rwa [abs_of_nonneg (norm_nonneg w)])]
      have h0 : ‖w - d⁻¹ • (u - z)‖ = 0 := by nlinarith [norm_nonneg (w - d⁻¹ • (u - z))]
      exact sub_eq_zero.1 (norm_eq_zero.1 h0)
    rw [hw_eq]
    exact VariationalAnalysis.smul_mem_innerFrechetNormalCone (inv_pos.2 hd_pos).le hz_norm

private lemma mem_innerFrechetSubdiff_infDist_of_mem_innerFrechetNormalCone
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H]
    {Ω : Set H} (hΩ : IsClosed Ω) (hne : Ω.Nonempty) {u w : H}
    (huΩ : u ∈ Ω) (hw_norm : ‖w‖ ≤ 1)
    (hw : w ∈ VariationalAnalysis.innerFrechetNormalCone Ω u) :
    w ∈ VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (Metric.infDist z Ω : EReal)) u := by
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
  obtain ⟨_, hnormal⟩ := VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos.1 hw
  obtain ⟨δ₁, hδ₁, hδ₁_ineq⟩ := hnormal (ε / 2) (half_pos hε)
  refine ⟨δ₁ / 2, half_pos hδ₁, fun y hynorm ↦ ?_⟩
  rw [EReal.toReal_coe, Metric.infDist_zero_of_mem huΩ, zero_add, EReal.coe_le_coe_iff]
  obtain ⟨z, hzΩ, hyz_dist, _⟩ :=
    VariationalAnalysis.exists_mem_innerFrechetNormalCone_of_isClosed hΩ hne y
  have hdy_le : Metric.infDist y Ω ≤ ‖y - u‖ := by
    rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem huΩ
  have hzu_le : ‖z - u‖ ≤ Metric.infDist y Ω + ‖y - u‖ := by
    have htri : ‖z - u‖ ≤ ‖z - y‖ + ‖y - u‖ := norm_sub_le_norm_sub_add_norm_sub z y u
    rw [norm_sub_rev z y, hyz_dist] at htri
    exact htri
  have hzu_lt : ‖z - u‖ < δ₁ := by linarith [half_lt_self hδ₁]
  have h1 : ⟪w, z - u⟫_ℝ ≤ (ε / 2) * (Metric.infDist y Ω + ‖y - u‖) :=
    (hδ₁_ineq z hzΩ hzu_lt).trans (mul_le_mul_of_nonneg_left hzu_le (half_pos hε).le)
  have h2 : ⟪w, y - z⟫_ℝ ≤ Metric.infDist y Ω :=
    (real_inner_le_norm w (y - z)).trans
      (by rw [hyz_dist]; nlinarith [Metric.infDist_nonneg (x := y) (s := Ω)])
  have hdecomp : ⟪w, y - u⟫_ℝ = ⟪w, y - z⟫_ℝ + ⟪w, z - u⟫_ℝ := by
    rw [← inner_add_right, sub_add_sub_cancel]
  linarith [mul_le_mul_of_nonneg_left hdy_le (half_pos hε).le]

/-- **Distance-function limiting subdifferential formula `\eqref{sub-dist}`**: for a nonempty
closed set `Ω` in a finite-dimensional real Hilbert space `H` and any `xBar ∈ Ω`,
`innerLimitingSubdiff (fun z ↦ (Metric.infDist z Ω : EReal)) xBar` equals
`innerLimitingNormalCone Ω xBar ∩ Metric.closedBall 0 1`. -/
theorem innerLimitingSubdiff_infDist_eq_inter_closedBall
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {Ω : Set H} (hΩ : IsClosed Ω) (hne : Ω.Nonempty) {xBar : H} (hxBar : xBar ∈ Ω) :
    VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (Metric.infDist z Ω : EReal)) xBar =
      VariationalAnalysis.innerLimitingNormalCone Ω xBar ∩ Metric.closedBall 0 1 := by
  ext wBar
  constructor
  · intro hwBar
    obtain ⟨_, _, u, w, hmem, hu, _, hw⟩ :=
      VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq.1 hwBar
    choose z hzΩ hz_xBar hz_norm using fun n ↦
      exists_nearest_mem_innerFrechetNormalCone_of_subdiff_infDist hΩ hne hxBar (hmem n)
    have hz_lim : Tendsto z atTop (nhds xBar) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) hz_xBar ?_
      simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hu).const_mul 2
    refine ⟨VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq.2
      ⟨z, w, hzΩ, hz_lim, hw, hz_norm⟩, ?_⟩
    exact Metric.isClosed_closedBall.mem_of_tendsto hw (Eventually.of_forall fun n ↦
      Metric.mem_closedBall.2 (by simpa [dist_zero_right] using
        norm_le_one_of_mem_innerFrechetSubdiff_infDist (hmem n)))
  · rintro ⟨hwBar_norm, hwBar_ball⟩
    have hwBar_le : ‖wBar‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hwBar_ball
    obtain ⟨u, w, huΩ, hu, hw, hmem⟩ :=
      VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq.1 hwBar_norm
    let c : ℕ → ℝ := fun n ↦ (max 1 ‖w n‖)⁻¹
    let w' : ℕ → H := fun n ↦ c n • w n
    have hc_nonneg : ∀ n, 0 ≤ c n := fun n ↦ inv_nonneg.2 (zero_le_one.trans (le_max_left 1 _))
    have hw'_le : ∀ n, ‖w' n‖ ≤ 1 := fun n ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hc_nonneg n), inv_mul_le_iff₀
        (zero_lt_one.trans_le (le_max_left 1 _)), mul_one]
      exact le_max_right 1 ‖w n‖
    have hc_lim : Tendsto c atTop (nhds 1) := by
      have hmax : Tendsto (fun n ↦ max (1 : ℝ) ‖w n‖) atTop (nhds 1) := by
        simpa [max_eq_left hwBar_le] using (tendsto_const_nhds (x := (1 : ℝ))).max hw.norm
      simpa using hmax.inv₀ one_ne_zero
    have hw'_lim : Tendsto w' atTop (nhds wBar) := by
      simpa using hc_lim.smul hw
    refine VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq.2
      ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, u, w', fun n ↦
        mem_innerFrechetSubdiff_infDist_of_mem_innerFrechetNormalCone hΩ hne (huΩ n) (hw'_le n)
          (VariationalAnalysis.smul_mem_innerFrechetNormalCone (hc_nonneg n) (hmem n)),
        hu, ?_, hw'_lim⟩
    simp only [EReal.toReal_coe]
    refine tendsto_const_nhds.congr fun n ↦ ?_
    rw [Metric.infDist_zero_of_mem hxBar, Metric.infDist_zero_of_mem (huΩ n)]

end DistanceSubdiff

/-! ### 4. Directional-Lipschitz Ball Bound and Calculus Rules -/

section DirectionalLipschitzCalculus

/-- **Proposition `\ref{constantdire}` (extended-real ball estimate)**: if `f : E → EReal` is
directionally Lipschitzian at `xBar`, there exist a unit vector `u : E`, `δ > 0`, and `L : ℝ`
controlling `f (z + t • v)` uniformly for `v ∈ Metric.ball u δ`, `z ∈ Metric.ball xBar δ`
with `(f z).toReal ∈ Metric.ball (f xBar).toReal δ`, and `t ∈ Set.Ioc 0 δ`. -/
theorem directionalLipschitz_ball_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} {xBar : E} (hf : VariationalAnalysis.IsDirectionallyLipschitzAt f xBar) :
    ∃ u : E, ‖u‖ = 1 ∧ ∃ δ > (0 : ℝ), ∃ L : ℝ,
      ∀ v ∈ Metric.ball u δ, ∀ z ∈ Metric.ball xBar δ,
        f z ≠ ⊤ → (f z).toReal ∈ Metric.ball (f xBar).toReal δ →
        ∀ t ∈ Set.Ioc (0 : ℝ) δ, f (z + t • v) ≤ (((f z).toReal + t * L : ℝ) : EReal) :=
  hf.exists_ball_le

/-- **Proposition `\ref{constantdire}` (real-valued ball estimate)**: specialization of
`directionalLipschitz_ball_bound` to real-valued functions coerced to `EReal`. -/
theorem directionalLipschitz_ball_bound_real
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {xBar : E}
    (hg : VariationalAnalysis.IsDirectionallyLipschitzAt (fun x ↦ (g x : EReal)) xBar) :
    ∃ u : E, ‖u‖ = 1 ∧ ∃ δ > (0 : ℝ), ∃ L : ℝ,
      ∀ v ∈ Metric.ball u δ, ∀ z ∈ Metric.ball xBar δ,
        g z ∈ Metric.ball (g xBar) δ →
        ∀ t ∈ Set.Ioc (0 : ℝ) δ, g (z + t • v) - g z ≤ t * L :=
  hg.exists_ball_coe_sub_le

/-- **Proposition `\ref{max}`(i) (sum rule along a common direction)**: if `ψ` and `φ` are both
directionally Lipschitzian at `xBar` along the same unit vector `u`, then `ψ + φ` is
directionally Lipschitzian at `xBar` along `u`. -/
theorem directionalLipschitz_add
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ φ : E → ℝ} {xBar u : E}
    (hψ : VariationalAnalysis.IsDirectionallyLipschitzAlongAt (fun x ↦ (ψ x : EReal)) xBar u)
    (hφ : VariationalAnalysis.IsDirectionallyLipschitzAlongAt (fun x ↦ (φ x : EReal)) xBar u) :
    VariationalAnalysis.IsDirectionallyLipschitzAlongAt
      (fun x ↦ ((ψ x + φ x : ℝ) : EReal)) xBar u :=
  hψ.add_coe hφ

/-- **Counterexample to literal Proposition `\ref{max}`(ii) without continuity of the strictly
inactive branch**: on `ℝ` at `xBar = 0` along `u = -1`, `φ(x) = 1 - 2x` and
`ψ(x) = if 0 < x then 1 - x + (1 / 2) x sin(1 / x) else 0` are both directionally Lipschitzian
at `0` along `-1`, yet `x ↦ max (ψ x) (φ x)` is not directionally Lipschitzian at `0` along
`-1`. -/
theorem not_directionalLipschitz_max_without_continuity :
    ∃ (ψ φ : ℝ → ℝ),
      VariationalAnalysis.IsDirectionallyLipschitzAlongAt (fun x ↦ (ψ x : EReal)) 0 (-1) ∧
      VariationalAnalysis.IsDirectionallyLipschitzAlongAt (fun x ↦ (φ x : EReal)) 0 (-1) ∧
      ¬ VariationalAnalysis.IsDirectionallyLipschitzAlongAt
        (fun x ↦ ((max (ψ x) (φ x) : ℝ) : EReal)) 0 (-1) := by
  let ψ : ℝ → ℝ := fun x ↦ if 0 < x then 1 - x + (1 / 2 : ℝ) * x * Real.sin (1 / x) else 0
  let φ : ℝ → ℝ := fun x ↦ 1 - 2 * x
  have hψ_pos_lb : ∀ {x : ℝ}, 0 < x → x < 1 / 4 → (5 / 8 : ℝ) < ψ x := by
    intro x hx0 hx4
    simp only [ψ, hx0, ↓reduceIte]
    have hsin : -1 ≤ Real.sin (1 / x) := Real.neg_one_le_sin (1 / x)
    nlinarith
  have hφ_dir :
      VariationalAnalysis.IsDirectionallyLipschitzAlongAt (fun x ↦ (φ x : EReal)) 0 (-1) := by
    refine (show VariationalAnalysis.IsLocallyLipschitzAt φ 0 from
      ⟨2, by norm_num, Set.univ, univ_mem, fun y _ z _ ↦ by
        dsimp [φ]
        rw [show 1 - 2 * y - (1 - 2 * z) = (-2) * (y - z) by ring, abs_mul]
        norm_num⟩).isDirectionallyLipschitzAlongAt_coe (by norm_num)
  have hψ_lsc : ∀ x : ℝ, LowerSemicontinuousAt ψ x := by
    intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have heq : ψ =ᶠ[nhds x] fun _ ↦ (0 : ℝ) :=
        Filter.Eventually.mono (Iio_mem_nhds hx) fun y hy ↦ ite_eq_right_iff.mpr fun h ↦
          absurd h (not_lt.2 hy.le)
      exact (continuousAt_const.congr heq.symm).lowerSemicontinuousAt
    · intro a ha
      change a < ψ 0 at ha
      have hψ0 : ψ 0 = 0 := by simp [ψ]
      rw [hψ0] at ha
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)] with y hy
      change a < ψ y
      by_cases hy0 : 0 < y
      · have hy4 : y < 1 / 4 := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy0] at hy
          exact hy
        have hgt := hψ_pos_lb hy0 hy4
        linarith
      · simp only [ψ, hy0, ↓reduceIte]
        exact ha
    · have heq : ψ =ᶠ[nhds x] fun y ↦ 1 - y + (1 / 2 : ℝ) * y * Real.sin (1 / y) :=
        Filter.Eventually.mono (Ioi_mem_nhds hx) fun y hy ↦ ite_eq_left_iff.mpr fun h ↦
          absurd hy h
      have hcont : ContinuousAt (fun y : ℝ ↦ 1 - y + (1 / 2 : ℝ) * y * Real.sin (1 / y)) x := by
        fun_prop (disch := exact hx.ne')
      exact (hcont.congr heq.symm).lowerSemicontinuousAt
  have hψ_dir :
      VariationalAnalysis.IsDirectionallyLipschitzAlongAt (fun x ↦ (ψ x : EReal)) 0 (-1) := by
    rw [VariationalAnalysis.isDirectionallyLipschitzAlongAt_coe_iff_exists_pos_le]
    refine ⟨Eventually.of_forall hψ_lsc, by norm_num, 1 / 4, by norm_num, 0,
      fun v hv z hz hψz t ht ↦ ?_⟩
    have hv_neg : v < 0 := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hv
      linarith
    have hz_nonpos : z ≤ 0 := by
      by_contra hz_pos
      push Not at hz_pos
      have hz4 : z < 1 / 4 := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hz_pos] at hz
        exact hz
      have hψ0 : ψ 0 = 0 := by simp [ψ]
      rw [Metric.mem_ball, Real.dist_eq, hψ0, sub_zero, abs_lt] at hψz
      linarith [hψ_pos_lb hz_pos hz4]
    have hztv_neg : z + t • v < 0 := by
      rw [smul_eq_mul]
      nlinarith [ht.1]
    simp only [ψ, not_lt.2 hz_nonpos, ↓reduceIte, not_lt.2 hztv_neg.le]
    simp
  refine ⟨ψ, φ, hψ_dir, hφ_dir, fun hmax ↦ ?_⟩
  obtain ⟨_, _, δ, hδ, L, hbd⟩ :=
    VariationalAnalysis.isDirectionallyLipschitzAlongAt_coe_iff_exists_pos_le.1 hmax
  let M : ℝ := max 1 (|L| + 1)
  obtain ⟨k, hk⟩ := exists_nat_gt (max (4 / δ) (8 * M))
  let N : ℝ := ((k : ℝ) + 1) * (2 * Real.pi)
  have hN_gt : max (4 / δ) (8 * M) < N := by
    have hk' : max (4 / δ) (8 * M) < (k : ℝ) + 1 := hk.trans (lt_add_one _)
    have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have hnn : 0 ≤ max (4 / δ) (8 * M) := le_trans (by positivity) (le_max_left _ _)
    nlinarith
  have hN_pos : 0 < N := lt_of_le_of_lt (le_trans (by positivity) (le_max_left _ _)) hN_gt
  let z : ℝ := N⁻¹
  let w : ℝ := (N + Real.pi / 2)⁻¹
  let t : ℝ := z - w
  have hz_pos : 0 < z := inv_pos.2 hN_pos
  have hw_pos : 0 < w := inv_pos.2 (by linarith [Real.pi_pos])
  have hw_lt_z : w < z := inv_lt_inv₀ (by linarith [Real.pi_pos]) hN_pos |>.2
    (by linarith [Real.pi_pos])
  have ht_pos : 0 < t := sub_pos.2 hw_lt_z
  have hz_lt_min : z < min (δ / 4) (1 / (8 * M)) := by
    have h4δ : 4 / δ < N := (le_max_left _ _).trans_lt hN_gt
    have h8M : 8 * M < N := (le_max_right _ _).trans_lt hN_gt
    refine lt_min ?_ ?_
    · rw [inv_lt_comm₀ hN_pos (div_pos hδ (by norm_num))]
      linarith [show (δ / 4)⁻¹ = 4 / δ by field_simp]
    · rw [inv_lt_comm₀ hN_pos (by positivity)]
      simpa using h8M
  have hsin_z : Real.sin (1 / z) = 0 := by
    have h1 : 1 / z = ((2 * (k + 1) : ℕ) : ℝ) * Real.pi := by
      dsimp [z, N]; push_cast; rw [one_div, inv_inv]; ring
    rw [h1]
    exact Real.sin_nat_mul_pi (2 * (k + 1))
  have hsin_w : Real.sin (1 / w) = 1 := by
    have h1 : 1 / w = Real.pi / 2 + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      dsimp [w, N]; push_cast; rw [one_div, inv_inv]; ring
    rw [h1, Real.sin_add_nat_mul_two_pi]
    exact Real.sin_pi_div_two
  have hg_z : max (ψ z) (φ z) = 1 - z := by
    have hψz : ψ z = 1 - z := by
      simp only [ψ, hz_pos, ↓reduceIte, hsin_z, mul_zero, add_zero]
    rw [hψz]
    exact max_eq_left (by dsimp [φ]; linarith)
  have hg_w : max (ψ w) (φ w) = 1 - w / 2 := by
    have hψw : ψ w = 1 - w / 2 := by
      simp only [ψ, hw_pos, ↓reduceIte, hsin_w, mul_one]
      ring
    rw [hψw]
    exact max_eq_left (by dsimp [φ]; linarith)
  have hg_0 : max (ψ 0) (φ 0) = 1 := by
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    have hφ0 : φ 0 = 1 := by simp [φ]
    rw [hψ0, hφ0]
    norm_num
  have hzt_eq : z + t • (-1 : ℝ) = w := by dsimp [t]; simp
  have hineq := hbd (-1) (Metric.mem_ball_self hδ) z
    (Metric.mem_ball.2 <| by
      rw [Real.dist_eq, sub_zero, abs_of_pos hz_pos]
      exact (hz_lt_min.trans_le (min_le_left _ _)).trans (by linarith))
    (Metric.mem_ball.2 <| by
      rw [Real.dist_eq, hg_z, hg_0, show 1 - z - 1 = -z by ring, abs_neg, abs_of_pos hz_pos]
      exact (hz_lt_min.trans_le (min_le_left _ _)).trans (by linarith))
    t ⟨ht_pos, by linarith [hz_lt_min.trans_le (min_le_left _ _)]⟩
  rw [hzt_eq, hg_w, hg_z] at hineq
  have ht_le : t ≤ 2 * z ^ 2 := by
    have hdiff : t = (Real.pi / 2) * z * w := by
      dsimp [t, z, w]
      have hN1 : N ≠ 0 := hN_pos.ne'
      have hN2 : N + Real.pi / 2 ≠ 0 := by linarith [Real.pi_pos]
      field_simp
      ring
    have hpi : Real.pi / 2 ≤ 2 := by linarith [Real.pi_le_four]
    have hzw : (Real.pi / 2) * z * w ≤ 2 * z * z := calc
      (Real.pi / 2) * z * w ≤ (2 * z) * w :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpi hz_pos.le) hw_pos.le
      _ ≤ (2 * z) * z := mul_le_mul_of_nonneg_left hw_lt_z.le (by positivity)
    rw [hdiff]
    linarith [show 2 * z * z = 2 * z ^ 2 by ring]
  have hL_le_M : L ≤ M := (le_abs_self L).trans ((le_add_of_nonneg_right zero_le_one).trans
    (le_max_right _ _))
  have hbound : 1 / 2 ≤ 2 * z * M := by
    have h1 : z / 2 ≤ 2 * z ^ 2 * M := by
      nlinarith [ht_le, hL_le_M, abs_nonneg L, le_max_left (1 : ℝ) (|L| + 1)]
    have h2 : z * (1 / 2) ≤ z * (2 * z * M) := by linarith
    exact (mul_le_mul_iff_right₀ hz_pos).1 h2
  have hz_small : 2 * z * M < 1 / 4 := by
    have hzM : z < 1 / (8 * M) := hz_lt_min.trans_le (min_le_right _ _)
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have h1 : z * (8 * M) < 1 := (lt_div_iff₀ (by positivity)).1 hzM
    linarith
  linarith

/-- **Repaired Proposition `\ref{max}`(ii) (sharp binary maximum with continuity of any strictly
inactive branch at `xBar`)**: if `ψ` and `φ` are both directionally Lipschitzian at `xBar` along
`u` and any strictly inactive branch (`ψ xBar < φ xBar` or `φ xBar < ψ xBar`) is continuous at
`xBar`, then `x ↦ max (ψ x) (φ x)` is directionally Lipschitzian at `xBar` along `u`. -/
theorem directionalLipschitz_max
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ φ : E → ℝ} {xBar u : E}
    (hψ : VariationalAnalysis.IsDirectionallyLipschitzAlongAt (fun x ↦ (ψ x : EReal)) xBar u)
    (hφ : VariationalAnalysis.IsDirectionallyLipschitzAlongAt (fun x ↦ (φ x : EReal)) xBar u)
    (hψc : ψ xBar < φ xBar → ContinuousAt ψ xBar)
    (hφc : φ xBar < ψ xBar → ContinuousAt φ xBar) :
    VariationalAnalysis.IsDirectionallyLipschitzAlongAt
      (fun x ↦ ((max (ψ x) (φ x) : ℝ) : EReal)) xBar u :=
  hψ.max_coe hφ hψc hφc

/-- **Repaired Proposition `\ref{max}`(ii) (binary maximum with continuity at `xBar`)**:
if `ψ` and `φ` are both directionally Lipschitzian at `xBar` along `u` and both are continuous
at `xBar`, then `x ↦ max (ψ x) (φ x)` is directionally Lipschitzian at `xBar` along `u`. -/
theorem directionalLipschitz_max_of_continuousAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ φ : E → ℝ} {xBar u : E}
    (hψ : VariationalAnalysis.IsDirectionallyLipschitzAlongAt (fun x ↦ (ψ x : EReal)) xBar u)
    (hφ : VariationalAnalysis.IsDirectionallyLipschitzAlongAt (fun x ↦ (φ x : EReal)) xBar u)
    (hψc : ContinuousAt ψ xBar) (hφc : ContinuousAt φ xBar) :
    VariationalAnalysis.IsDirectionallyLipschitzAlongAt
      (fun x ↦ ((max (ψ x) (φ x) : ℝ) : EReal)) xBar u :=
  hψ.max_coe_of_continuousAt hφ hψc hφc

/-- **Repaired Proposition `\ref{max}`(ii) (binary maximum at a tie point `ψ xBar = φ xBar`)**:
if `ψ` and `φ` are both directionally Lipschitzian at `xBar` along `u` and `ψ xBar = φ xBar`,
then `x ↦ max (ψ x) (φ x)` is directionally Lipschitzian at `xBar` along `u`. -/
theorem directionalLipschitz_max_of_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ φ : E → ℝ} {xBar u : E}
    (hψ : VariationalAnalysis.IsDirectionallyLipschitzAlongAt (fun x ↦ (ψ x : EReal)) xBar u)
    (hφ : VariationalAnalysis.IsDirectionallyLipschitzAlongAt (fun x ↦ (φ x : EReal)) xBar u)
    (heq : ψ xBar = φ xBar) :
    VariationalAnalysis.IsDirectionallyLipschitzAlongAt
      (fun x ↦ ((max (ψ x) (φ x) : ℝ) : EReal)) xBar u :=
  hψ.max_coe_of_eq hφ heq

/-- **Repaired Proposition `\ref{max}`(ii) (finite pointwise maximum `Finset.sup'`)**:
for a nonempty finite family `g : ι → E → ℝ` of functions directionally Lipschitzian at `xBar`
along `u` and continuous at `xBar`, `x ↦ s.sup' hs (fun i ↦ g i x)` is directionally
Lipschitzian at `xBar` along `u`. -/
theorem directionalLipschitz_sup'
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset ι} (hs : s.Nonempty) {g : ι → E → ℝ} {xBar u : E}
    (hdir : ∀ i ∈ s,
      VariationalAnalysis.IsDirectionallyLipschitzAlongAt (fun x ↦ (g i x : EReal)) xBar u)
    (hcont : ∀ i ∈ s, ContinuousAt (g i) xBar) :
    VariationalAnalysis.IsDirectionallyLipschitzAlongAt
      (fun x ↦ ((s.sup' hs (fun i ↦ g i x) : ℝ) : EReal)) xBar u :=
  VariationalAnalysis.isDirectionallyLipschitzAlongAt_sup'_coe_of_continuousAt hs hdir hcont

end DirectionalLipschitzCalculus

/-! ### 5. Exact Metric-Distance Penalization -/

section ExactPenalization

/-- **Counterexample to literal Theorem `\ref{minindirectionally}` without hypertangent
inwardness**: although `Set.Ici (0 : ℝ)` is closed and `0` minimizes the continuous function
`VariationalAnalysis.realCbrt` on `Set.Ici (0 : ℝ)`, which is directionally Lipschitzian at `0`
(along `-1`), the penalized objective `x ↦ realCbrt x + τ * Metric.infDist x (Set.Ici 0)` fails
to have a local minimum at `0` for every real weight `τ : ℝ`. -/
theorem not_exact_penalization_without_hypertangent (τ : ℝ) :
    ¬ IsLocalMin (fun x : ℝ ↦ VariationalAnalysis.realCbrt x +
      τ * Metric.infDist x (Set.Ici (0 : ℝ))) 0 :=
  VariationalAnalysis.not_isLocalMin_realCbrt_add_mul_infDist_Ici_zero τ

/-- **Full-hypothesis refutation of literal Theorem `\ref{minindirectionally}`**: for
`Ω = Set.Ici 0`, `f = VariationalAnalysis.realCbrt`, and `xBar = 0`, every standing hypothesis of
Theorem `\ref{minindirectionally}` (`IsClosed Ω`, `Ω.Nonempty`, `Continuous f`,
`IsDirectionallyLipschitz (fun x ↦ (f x : EReal))`, `xBar ∈ Ω`, and `IsMinOn f Ω xBar`) holds,
yet no penalty parameter `τ : ℝ` makes `0` a local minimum of `f + τ * Metric.infDist · Ω`. -/
theorem not_minindirectionally_without_hypertangent :
    let Ω : Set ℝ := Set.Ici (0 : ℝ)
    let f : ℝ → ℝ := VariationalAnalysis.realCbrt
    let xBar : ℝ := 0
    IsClosed Ω ∧
    Ω.Nonempty ∧
    Continuous f ∧
    VariationalAnalysis.IsDirectionallyLipschitz (fun x ↦ (f x : EReal)) ∧
    xBar ∈ Ω ∧
    IsMinOn f Ω xBar ∧
    ∀ τ : ℝ, ¬ IsLocalMin (fun x ↦ f x + τ * Metric.infDist x Ω) xBar :=
  ⟨isClosed_Ici, ⟨0, (le_rfl : (0 : ℝ) ∈ Set.Ici 0)⟩, VariationalAnalysis.continuous_realCbrt,
    VariationalAnalysis.isDirectionallyLipschitz_realCbrt, (le_rfl : (0 : ℝ) ∈ Set.Ici 0),
    VariationalAnalysis.isMinOn_realCbrt_Ici_zero,
    not_exact_penalization_without_hypertangent⟩

/-- **Repaired Theorem `\ref{minindirectionally}` (exact distance penalization along a Clarke
hypertangent)**: if `Ω` is closed, `xBar` is a local minimizer of `f` on `Ω`, `f` is continuous
at `xBar`, and `f` is directionally Lipschitzian at `xBar` along a Clarke hypertangent `u` to
`Ω` at `xBar`, then there exists `τ₀ ≥ 0` such that `x ↦ f x + τ * Metric.infDist x Ω` has an
unconstrained local minimum at `xBar` for all `τ ≥ τ₀`. -/
theorem exact_penalization_of_isClarkeHypertangentAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ : IsClosed Ω) {f : E → ℝ} {xBar u : E}
    (hmin : IsLocalMinOn f Ω xBar) (hcont : ContinuousAt f xBar)
    (hdir : VariationalAnalysis.IsDirectionallyLipschitzAlongAt (fun x ↦ (f x : EReal)) xBar u)
    (hhyp : VariationalAnalysis.IsClarkeHypertangentAt Ω xBar u) :
    ∃ τ₀ : ℝ, 0 ≤ τ₀ ∧ ∀ τ ≥ τ₀, IsLocalMin (fun x ↦ f x + τ * Metric.infDist x Ω) xBar :=
  VariationalAnalysis.exists_penalty_isLocalMin_add_mul_infDist_of_isClarkeHypertangentAt
    hΩ hmin hcont hdir hhyp

/-- **Non-vacuity witness for repaired Theorem `\ref{minindirectionally}` on a non-Lipschitz
objective**: for `Ω = Set.Iic 0`, `f x = max 0 (realCbrt x)`, `xBar = 0`, and `u = -1`, `f` is
continuous and directionally Lipschitzian at `0` along the Clarke hypertangent `-1` without being
locally Lipschitz at `0`, and `exact_penalization_of_isClarkeHypertangentAt` yields exact
penalization at `0`. -/
theorem exists_nontrivial_exact_penalization_hypertangent_witness :
    let Ω : Set ℝ := Set.Iic (0 : ℝ)
    let f : ℝ → ℝ := fun x ↦ max 0 (VariationalAnalysis.realCbrt x)
    let xBar : ℝ := 0
    let u : ℝ := -1
    IsClosed Ω ∧
    Continuous f ∧
    ¬ VariationalAnalysis.IsLocallyLipschitzAt f xBar ∧
    IsLocalMinOn f Ω xBar ∧
    VariationalAnalysis.IsDirectionallyLipschitzAlongAt (fun x ↦ (f x : EReal)) xBar u ∧
    VariationalAnalysis.IsClarkeHypertangentAt Ω xBar u ∧
    ∃ τ₀ : ℝ, 0 ≤ τ₀ ∧ ∀ τ ≥ τ₀, IsLocalMin (fun x ↦ f x + τ * Metric.infDist x Ω) xBar := by
  let Ω : Set ℝ := Set.Iic (0 : ℝ)
  let f : ℝ → ℝ := fun x ↦ max 0 (VariationalAnalysis.realCbrt x)
  let xBar : ℝ := 0
  let u : ℝ := -1
  have hΩ : IsClosed Ω := isClosed_Iic
  have hcont : Continuous f := continuous_const.max VariationalAnalysis.continuous_realCbrt
  have hnot_lip : ¬ VariationalAnalysis.IsLocallyLipschitzAt f xBar := by
    intro hlip
    obtain ⟨K, hK⟩ := VariationalAnalysis.isLocallyLipschitzAt_iff.1 hlip
    obtain ⟨_, U, hU, hlipU⟩ := VariationalAnalysis.isLocallyLipschitzWithAt_iff.1 hK
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
    let s : ℝ := (max 1 (|K| + 1) + r⁻¹ + 1)⁻¹
    have hden_pos : 0 < max 1 (|K| + 1) + r⁻¹ + 1 := by positivity
    have hs_pos : 0 < s := inv_pos.2 hden_pos
    have hs_lt_one : s < 1 := by
      have h1 : (1 : ℝ) < max 1 (|K| + 1) + r⁻¹ + 1 := by
        linarith [le_max_left (1 : ℝ) (|K| + 1), inv_pos.2 hr]
      exact (inv_lt_one_of_one_lt₀ h1)
    have hs3_lt_s : s ^ 3 < s := by
      nlinarith [sq_nonneg s, hs_pos, hs_lt_one]
    have hs_lt_r : s < r := by
      have h1 : r⁻¹ < max 1 (|K| + 1) + r⁻¹ + 1 := by
        linarith [le_max_left (1 : ℝ) (|K| + 1)]
      simpa [s, inv_inv] using inv_strictAnti₀ (inv_pos.2 hr) h1
    have hs3_mem : s ^ 3 ∈ U := hball <| Metric.mem_ball.2 <| by
      rw [Real.dist_eq, sub_zero, abs_of_pos (pow_pos hs_pos 3)]
      exact hs3_lt_s.trans hs_lt_r
    have hineq := hlipU (s ^ 3) hs3_mem 0 (hball (Metric.mem_ball_self hr))
    have hcbrt_s3 : VariationalAnalysis.realCbrt (s ^ 3) = s :=
      VariationalAnalysis.realCbrt_pow_three s
    have hf_s3 : f (s ^ 3) = s := by
      dsimp [f]
      rw [hcbrt_s3]
      exact max_eq_right hs_pos.le
    have hf_0 : f 0 = 0 := by
      simp [f, VariationalAnalysis.realCbrt_zero]
    rw [hf_s3, hf_0, sub_zero, sub_zero, Real.norm_eq_abs, abs_of_pos hs_pos,
      abs_of_pos (pow_pos hs_pos 3)] at hineq
    have hK_lt : K < max 1 (|K| + 1) + r⁻¹ + 1 := by
      have hle : K ≤ |K| := le_abs_self K
      have hle2 : |K| + 1 ≤ max 1 (|K| + 1) := le_max_right _ _
      linarith [inv_pos.2 hr]
    have hKs : s * K < 1 := by
      have h1 : K < s⁻¹ := by simpa [s, inv_inv] using hK_lt
      calc s * K < s * s⁻¹ := mul_lt_mul_of_pos_left h1 hs_pos
        _ = 1 := mul_inv_cancel₀ hs_pos.ne'
    have hs2_lt_one : s ^ 2 < 1 := by nlinarith [hs_pos, hs_lt_one]
    have hmul_le : K * s ^ 3 = (s * K) * s ^ 2 := by ring
    nlinarith [mul_le_mul_of_nonneg_left hs2_lt_one.le hs_pos.le]
  have hmin : IsLocalMinOn f Ω xBar :=
    (show IsMinOn f Ω xBar from fun x _ ↦ by
      simp only [f, xBar, VariationalAnalysis.realCbrt_zero, max_self]
      exact le_max_left _ _).isLocalMinOn
  have hzero_dir :
      VariationalAnalysis.IsDirectionallyLipschitzAlongAt (fun _ : ℝ ↦ ((0 : ℝ) : EReal))
        xBar u :=
    (VariationalAnalysis.isLocallyLipschitzAt_iff.2
      ⟨0, VariationalAnalysis.isLocallyLipschitzWithAt_iff.2
        ⟨le_rfl, Set.univ, univ_mem, fun _ _ _ _ ↦ by simp⟩⟩).isDirectionallyLipschitzAlongAt_coe
      (by norm_num)
  have hdir : VariationalAnalysis.IsDirectionallyLipschitzAlongAt (fun x ↦ (f x : EReal)) xBar u :=
    directionalLipschitz_max_of_eq hzero_dir
      VariationalAnalysis.isDirectionallyLipschitzAlongAt_realCbrt_zero_neg_one
      VariationalAnalysis.realCbrt_zero.symm
  have hhyp : VariationalAnalysis.IsClarkeHypertangentAt Ω xBar u :=
    VariationalAnalysis.isClarkeHypertangentAt_of_convex_of_mem_interior (convex_Iic 0)
      (by simp [xBar]) ⟨1, zero_lt_one, by simp [xBar, u]⟩
  exact ⟨hΩ, hcont, hnot_lip, hmin, hdir, hhyp,
    exact_penalization_of_isClarkeHypertangentAt hΩ hmin hcont.continuousAt hdir hhyp⟩

/-- **Exact distance penalization for locally Lipschitz objectives** (Clarke's exact penalty
principle): if `xBar ∈ Ω`, `IsLocalMinOn f Ω xBar`, and `IsLocallyLipschitzAt f xBar`, then
there exists `τ₀ > 0` such that `x ↦ f x + τ * Metric.infDist x Ω` has an unconstrained local
minimum at `xBar` for all `τ ≥ τ₀`. -/
theorem exact_penalization_of_isLocallyLipschitzAt
    {E : Type*} [SeminormedAddCommGroup E]
    {Ω : Set E} {f : E → ℝ} {xBar : E}
    (hx : xBar ∈ Ω) (hmin : IsLocalMinOn f Ω xBar)
    (hlip : VariationalAnalysis.IsLocallyLipschitzAt f xBar) :
    ∃ τ₀ > (0 : ℝ), ∀ τ ≥ τ₀, IsLocalMin (fun x ↦ f x + τ * Metric.infDist x Ω) xBar :=
  hlip.exists_pos_isLocalMin_add_mul_infDist hx hmin

/-- **Explicit-threshold exact distance penalization for locally `K`-Lipschitz objectives**: if
`xBar ∈ Ω`, `IsLocalMinOn f Ω xBar`, `IsLocallyLipschitzWithAt K f xBar`, and `K ≤ τ`, then
`xBar` is an unconstrained local minimizer of `x ↦ f x + τ * Metric.infDist x Ω`. -/
theorem exact_penalization_of_isLocallyLipschitzWithAt
    {E : Type*} [SeminormedAddCommGroup E]
    {Ω : Set E} {K τ : ℝ} {f : E → ℝ} {xBar : E}
    (hx : xBar ∈ Ω) (hmin : IsLocalMinOn f Ω xBar)
    (hlip : VariationalAnalysis.IsLocallyLipschitzWithAt K f xBar) (hKτ : K ≤ τ) :
    IsLocalMin (fun x ↦ f x + τ * Metric.infDist x Ω) xBar :=
  hlip.isLocalMin_add_mul_infDist hx hmin hKτ

end ExactPenalization

end Papers.arxiv_2511_16336
