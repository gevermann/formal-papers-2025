module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kharitenko, Zebang Shen, Riccardo de
   Santi, Niao He, Florian Doerfler, "Landing with the Score: Riemannian Optimization through
   Denoising", arXiv:2509.23357 (v2), https://arxiv.org/abs/2509.23357. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_23357.GradientDescent

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Compactness.Compact

/-!
# Errata Counterexamples and Non-Vacuity Witnesses for Discretized Landing and DRGD

Formalizes concrete counterexamples to the source paper's Section 5 Theorem 5
(`thm:riemannianGradientDescent`) errata (`iclr2026_conference_camera.tex:609,622,2472,2481`) and
unconditional intended-domain non-vacuity witnesses for Appendix G.1 Theorem 24 and Section 5
Theorem 5 of `arXiv:2509.23357v2` under standard Lean axioms inside
`namespace Papers.«arxiv-2509.23357»`.
-/

public section

namespace Papers.arxiv_2509_23357

open Filter Function InnerProductSpace MeasureTheory Metric ProbabilityTheory Real Set
open scoped ContDiff ENNReal Gradient Manifold NNReal RealInnerProductSpace Topology

noncomputable section

/-! ### 5. Section 5 Theorem 5 Errata Counterexamples -/

section ErrataCounterexamples

/-- Any point $z$ on `segment ℝ x y` satisfies $\mathrm{dist}(z, x) \le \|y - x\|$. -/
private lemma dist_left_le_of_mem_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y z : E} (hz : z ∈ segment ℝ x y) : dist z x ≤ ‖y - x‖ := by
  rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
  have hvec : a • x + b • y - x = b • (y - x) := by
    calc a • x + b • y - x = a • x + b • y - (a + b) • x := by rw [hab, one_smul]
      _ = b • (y - x) := by module
  rw [dist_eq_norm, hvec, norm_smul, Real.norm_of_nonneg hb]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

/-- Gradient of the second coordinate projection $z \mapsto z_1$ on $\mathbb{R}^2$ is $e_2$. -/
private lemma hasGradientAt_coord1_e2 (z : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) !₂[0, 1] z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt.congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [PiLp.inner_apply, Fin.sum_univ_two]

/-- Exact Euclidean distance from $r e_1$ ($r \ge 0$) to `unitCircle` is $|r - 1|$. -/
private lemma infDist_smul_unitCircleBase {r : ℝ} (hr : 0 ≤ r) :
    Metric.infDist (r • unitCircleBase) unitCircle = |r - 1| := by
  refine le_antisymm ?_ ((Metric.le_infDist unitCircle_nonempty).mpr fun q hq ↦ ?_)
  · refine (Metric.infDist_le_dist_of_mem unitCircleBase_mem_unitCircle).trans_eq ?_
    rw [dist_eq_norm, show r • unitCircleBase - unitCircleBase = (r - 1) • unitCircleBase by module,
      norm_smul, Real.norm_eq_abs, norm_unitCircleBase, mul_one]
  · have hq1 : ‖q‖ = 1 := by simpa [unitCircle_def, Metric.mem_sphere, dist_zero_right] using hq
    have hr1 : ‖r • unitCircleBase‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr, norm_unitCircleBase, mul_one]
    calc |r - 1| = |‖r • unitCircleBase‖ - ‖q‖| := by rw [hr1, hq1]
      _ ≤ dist (r • unitCircleBase) q := by rw [dist_eq_norm]; exact abs_norm_sub_norm_le _ _

/-- Exact Euclidean distance from any point $w \in \mathbb{R}^2$ to `Metric.sphere 0 R` ($R > 0$)
is $|\|w\| - R|$. -/
private lemma infDist_sphere_zero {R : ℝ} (hR : 0 < R) (w : EuclideanSpace ℝ (Fin 2)) :
    Metric.infDist w (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R) = |‖w‖ - R| := by
  have hp₀ : R • unitCircleBase ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le,
      norm_unitCircleBase, mul_one]
  refine le_antisymm ?_ ((Metric.le_infDist ⟨_, hp₀⟩).mpr fun q hq ↦ ?_)
  · by_cases hw0 : w = 0
    · subst hw0
      refine (Metric.infDist_le_dist_of_mem hp₀).trans_eq ?_
      rw [dist_zero_left, norm_smul, Real.norm_of_nonneg hR.le, norm_unitCircleBase, mul_one,
        norm_zero, zero_sub, abs_neg, abs_of_pos hR]
    · set p : EuclideanSpace ℝ (Fin 2) := (R / ‖w‖) • w
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hp_mem : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ hw_pos.ne']
      refine (Metric.infDist_le_dist_of_mem hp_mem).trans_eq ?_
      calc dist w p
          = ‖(1 - R / ‖w‖) • w‖ := by
              rw [dist_eq_norm, show w - p = (1 - R / ‖w‖) • w by dsimp [p]; module]
        _ = |1 - R / ‖w‖| * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ = |(1 - R / ‖w‖) * ‖w‖| := by rw [abs_mul, abs_of_pos hw_pos]
        _ = |‖w‖ - R| := by congr 1; field_simp [hw_pos.ne']
  · have hqR : ‖q‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hq
    rw [dist_eq_norm, ← hqR]; exact abs_norm_sub_norm_le w q

/-- Erratum counterexample for Section 5 Theorem 5 (`thm:riemannianGradientDescent`,
`iclr2026_conference_camera.tex:622`) under `ProjUniformApprox`: the theorem claims accumulation
points
satisfy $x_* \in \overline{\mathcal{T}}(\epsilon)$ instead of $\overline{\mathcal{T}}(\epsilon')$.
On $\mathbb{S}^1$ with $\tau = 1/3$, $\epsilon = 1/12 < \epsilon' = 1/6 \le \tau/2$, $f \equiv 0$,
and $s(z) = \pi(z) - \epsilon' e_1$, every iterate $x_k$ ($k \ge 1$) equals
$\frac{5}{6} e_1 \in \overline{\mathcal{T}}(\epsilon') \setminus \overline{\mathcal{T}}(\epsilon)$.
-/
theorem erratum_drgd_closedTube_eps :
    let τ : ℝ := 1 / 3
    let ε : ℝ := 1 / 12
    let ε' : ℝ := 1 / 6
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    let s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ Metric.nearestPointProj unitCircle z - ε' • unitCircleBase
    let γ : ℕ → ℝ := fun _ ↦ 1
    let x := drgdIterates s f γ unitCircleBase
    0 < ε ∧ ε < ε' ∧ ε' ≤ τ / 2 ∧
    ProjUniformApprox unitCircle τ ε' s ∧
    unitCircleBase ∈ tubularNhbd unitCircle (τ / 2) ∧
    ((5 / 6 : ℝ) • unitCircleBase) ∈ closedTubularNhbd unitCircle ε' ∧
    MapClusterPt ((5 / 6 : ℝ) • unitCircleBase) atTop x ∧
    ∀ xStar, MapClusterPt xStar atTop x → xStar ∉ closedTubularNhbd unitCircle ε := by
  intro τ ε ε' f s γ x
  obtain ⟨_, _, hUC⟩ := unitCircle_inManifold
  have happrox : ProjUniformApprox unitCircle τ ε' s := fun z hz ↦ by
    refine ⟨?_, ?_⟩
    · rw [show s z - Metric.nearestPointProj unitCircle z = (-ε') • unitCircleBase by
        dsimp [s]; module, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < ε'), norm_unitCircleBase, mul_one]
    · have hz_tube := ofReal_infDist_lt_federerReachEdist_of_mem_tubularNhbd unitCircle_nonempty
        (by rw [federerReachEdist_unitCircle]; exact ENNReal.ofReal_le_one.mpr (by norm_num)) hz
      have hπ_diff : DifferentiableAt ℝ (Metric.nearestPointProj unitCircle) z :=
        (contDiffAt_nearestPointProj hUC le_rfl hz_tube).differentiableAt (by simp)
      have hs_fd : fderiv ℝ s z = fderiv ℝ (Metric.nearestPointProj unitCircle) z :=
        (hπ_diff.hasFDerivAt.sub_const (ε' • unitCircleBase)).fderiv
      rw [hs_fd, ← projJacobian_def, sub_self, norm_zero]; norm_num
  have hgrad0 : ∀ w : EuclideanSpace ℝ (Fin 2), ∇ f w = 0 := fun w ↦
    (hasGradientAt_const w (0 : ℝ)).gradient
  have hx_eq : ∀ k ≥ 1, x k = (5 / 6 : ℝ) • unitCircleBase := by
    intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    induction m with
    | zero =>
        change drgdStep s f (γ 0) unitCircleBase = (5 / 6 : ℝ) • unitCircleBase
        rw [drgdStep_def, hgrad0, map_zero, smul_zero, sub_zero]
        dsimp [s]; rw [Metric.nearestPointProj_of_mem unitCircleBase_mem_unitCircle]
        dsimp [ε']; module
    | succ j ih =>
        have hprev := ih (by omega)
        change drgdStep s f (γ (j + 1)) (x (j + 1)) = (5 / 6 : ℝ) • unitCircleBase
        rw [drgdStep_def, hgrad0, map_zero, smul_zero, sub_zero, hprev]
        have hne0 : (5 / 6 : ℝ) • unitCircleBase ≠ 0 := fun h0 ↦ by
          have := congrArg norm h0
          rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_unitCircleBase, mul_one,
            norm_zero] at this
          norm_num at this
        have hπ : Metric.nearestPointProj unitCircle ((5 / 6 : ℝ) • unitCircleBase) =
            unitCircleBase := by
          rw [nearestPointProj_unitCircle hne0, norm_smul, Real.norm_of_nonneg (by norm_num),
            norm_unitCircleBase, mul_one, smul_smul]; norm_num
        dsimp [s]; rw [hπ]; dsimp [ε']; module
  have htend : Tendsto x atTop (𝓝 ((5 / 6 : ℝ) • unitCircleBase)) :=
    tendsto_atTop_of_eventually_const (i₀ := 1) hx_eq
  have hinf : Metric.infDist ((5 / 6 : ℝ) • unitCircleBase) unitCircle = 1 / 6 := by
    rw [infDist_smul_unitCircleBase (by norm_num)]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, happrox,
    self_subset_tubularNhbd unitCircle (by norm_num) unitCircleBase_mem_unitCircle,
    (mem_closedTubularNhbd_iff_infDist_le unitCircle_nonempty (by norm_num)).mpr hinf.le,
    htend.mapClusterPt, fun xStar hxStar hmem ↦ ?_⟩
  have hxStar_cl : ClusterPt xStar (𝓝 ((5 / 6 : ℝ) • unitCircleBase)) :=
    ClusterPt.mono hxStar htend
  rw [eq_of_nhds_neBot hxStar_cl,
    mem_closedTubularNhbd_iff_infDist_le unitCircle_nonempty (by norm_num), hinf] at hmem
  norm_num at hmem

/-- Literal `ScoreUniformApprox` counterexample for Section 5 Theorem 5
(`iclr2026_conference_camera.tex:622`) using the exact Tweedie score $s = \pi_\sigma$
($\sigma = 1$) of
the symmetric two-point probability measure $\mu = \frac{1}{2}\delta_{e_1} +
\frac{1}{2}\delta_{-e_1}$ supported on $\mathbb{S}^1$: `ScoreUniformApprox` holds for every
$\epsilon > 0$, yet starting from $x_0 = e_1$ with $f \equiv 0$, every iterate $x_k$ ($k \ge 1$)
contracts into $\{t e_1 \mid 0 \le t \le \frac{e^2 - 1}{e^2 + 1}\}$, so no accumulation point lies
in $\overline{\mathcal{T}}(\epsilon)$ for $\epsilon = \frac{1}{2}(1 - \frac{e^2 - 1}{e^2 + 1}) > 0$.
-/
theorem erratum_drgd_closedTube_eps_tweedie :
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac unitCircleBase +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (-unitCircleBase)
    let σ : ℝ := 1
    let τ : ℝ := 1 / 3
    let r_max : ℝ := (Real.exp 2 - 1) / (Real.exp 2 + 1)
    let ε : ℝ := (1 - r_max) / 2
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    let s := tweedieScore μ σ
    let γ : ℕ → ℝ := fun _ ↦ 1
    let x := drgdIterates s f γ unitCircleBase
    IsProbabilityMeasure μ ∧
    (∀ p ∈ μ.support, p ∈ unitCircle) ∧
    0 < ε ∧
    ScoreUniformApprox μ σ unitCircle τ ε s ∧
    (∃ xStar, MapClusterPt xStar atTop x) ∧
    ∀ xStar, MapClusterPt xStar atTop x → xStar ∉ closedTubularNhbd unitCircle ε := by
  intro μ σ τ r_max ε f s γ x
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
      smul_eq_mul, one_div]
    simpa [one_div] using ENNReal.add_halves 1⟩
  have hsupp : ∀ p ∈ μ.support, p ∈ unitCircle := fun p hp ↦ by
    by_contra hp_not
    have hnot1 : p ≠ unitCircleBase := fun h ↦ hp_not (h ▸ unitCircleBase_mem_unitCircle)
    have hnot2 : p ≠ -unitCircleBase := fun h ↦ hp_not (by
      rw [h, unitCircle_def, Metric.mem_sphere, dist_zero_right, norm_neg]
      exact norm_unitCircleBase)
    rw [Measure.mem_support_iff] at hp
    apply hp
    have hopen : IsOpen
        (({unitCircleBase}ᶜ ∩ {-unitCircleBase}ᶜ) : Set (EuclideanSpace ℝ (Fin 2))) :=
      isClosed_singleton.isOpen_compl.inter isClosed_singleton.isOpen_compl
    refine Filter.eventually_smallSets.mpr
      ⟨({unitCircleBase}ᶜ ∩ {-unitCircleBase}ᶜ : Set (EuclideanSpace ℝ (Fin 2))),
        hopen.mem_nhds ⟨hnot1, hnot2⟩, fun t ht ↦ ?_⟩
    have hμ_zero : μ ({unitCircleBase}ᶜ ∩ {-unitCircleBase}ᶜ) = 0 := by
      simp [μ, Measure.dirac_apply' _ hopen.measurableSet]
    simp [measure_mono_null ht hμ_zero]
  have hexp2_gt1 : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hr_lt1 : r_max < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hscore_approx : ScoreUniformApprox μ σ unitCircle τ ε s := fun z _ ↦
    ⟨by simp [s, hε_pos.le], by
      rw [show fderiv ℝ s z = scoreProjector μ σ z from
        fderiv_tweedieScore_eq_scoreProjector (μ := μ) one_pos z, sub_self, norm_zero]
      exact hε_pos.le⟩
  have hint_mu : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (h : EuclideanSpace ℝ (Fin 2) → F),
      ∫ y, h y ∂μ = (1 / 2 : ℝ) • h unitCircleBase + (1 / 2 : ℝ) • h (-unitCircleBase) := by
    intro F _ _ _ h
    rw [show μ = (1 / 2 : ℝ≥0∞) • Measure.dirac unitCircleBase +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (-unitCircleBase) from rfl,
      integral_add_measure ((integrable_dirac (by norm_num)).smul_measure (by norm_num))
        ((integrable_dirac (by norm_num)).smul_measure (by norm_num)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]; simp
  have htweedie_smul : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ∃ t' : ℝ, 0 ≤ t' ∧ t' ≤ r_max ∧ s (t • unitCircleBase) = t' • unitCircleBase := by
    intro t ht0 ht1
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ -‖t • unitCircleBase - y‖ ^ 2 / (2 * 1 ^ 2)
    have hφ1 : φ unitCircleBase = -(t - 1) ^ 2 / 2 := by
      dsimp [φ]
      rw [show t • unitCircleBase - unitCircleBase = (t - 1) • unitCircleBase by module,
        norm_smul, Real.norm_eq_abs, norm_unitCircleBase, mul_one, sq_abs]; ring
    have hφ2 : φ (-unitCircleBase) = -(t + 1) ^ 2 / 2 := by
      dsimp [φ]
      rw [show t • unitCircleBase - (-unitCircleBase) = (t + 1) • unitCircleBase by module,
        norm_smul, Real.norm_eq_abs, norm_unitCircleBase, mul_one, sq_abs]; ring
    set w₁ : ℝ := Real.exp (-(t - 1) ^ 2 / 2)
    set w₂ : ℝ := Real.exp (-(t + 1) ^ 2 / 2)
    have hw₁_pos : 0 < w₁ := Real.exp_pos _
    have hw₂_pos : 0 < w₂ := Real.exp_pos _
    have hs_eq : s (t • unitCircleBase) = ((w₁ - w₂) / (w₁ + w₂)) • unitCircleBase := by
      dsimp [s]
      rw [tweedieScore_eq_posteriorMean (μ := μ) one_pos, posteriorMean_def, posteriorMeasure_def,
        MeasureTheory.integral_tilted]
      change ∫ y, (Real.exp (φ y) / ∫ u, Real.exp (φ u) ∂μ) • y ∂μ = _
      have hint_R := hint_mu (fun u ↦ Real.exp (φ u))
      rw [hint_R, hint_mu (fun y ↦ (Real.exp (φ y) / _) • y), hφ1, hφ2]
      set D : ℝ := (1 / 2 : ℝ) * w₁ + (1 / 2 : ℝ) * w₂
      have hD_pos : 0 < D := by positivity
      change (1 / 2 : ℝ) • ((w₁ / D) • unitCircleBase) +
        (1 / 2 : ℝ) • ((w₂ / D) • (-unitCircleBase)) = _
      rw [smul_neg, smul_neg, ← sub_eq_add_neg, smul_smul, smul_smul, ← sub_smul]
      congr 1; dsimp [D]; field_simp [hw₁_pos.ne', hw₂_pos.ne']
    have hw_rel : w₁ = w₂ * Real.exp (2 * t) := by
      dsimp [w₁, w₂]; rw [← Real.exp_add]; congr 1; ring
    have hexp_ge1 : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
    have hexp_le : Real.exp (2 * t) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
    set t' : ℝ := (w₁ - w₂) / (w₁ + w₂)
    have ht'_eq : t' = (Real.exp (2 * t) - 1) / (Real.exp (2 * t) + 1) := by
      dsimp [t']; rw [hw_rel]; field_simp [hw₂_pos.ne']
    have ht'_le : t' ≤ r_max := by
      rw [ht'_eq]; dsimp [r_max]; rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
    exact ⟨t', by rw [ht'_eq]; exact div_nonneg (by linarith) (by positivity), ht'_le, hs_eq⟩
  have hgrad0 : ∀ w : EuclideanSpace ℝ (Fin 2), ∇ f w = 0 := fun w ↦
    (hasGradientAt_const w (0 : ℝ)).gradient
  have hx_prop : ∀ k : ℕ, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1 ≤ k → t ≤ r_max) ∧
      x k = t • unitCircleBase := by
    intro k; induction k with
    | zero =>
        exact ⟨1, zero_le_one, le_rfl, fun h ↦ absurd h (by omega),
          (one_smul ℝ unitCircleBase).symm⟩
    | succ m ih =>
        obtain ⟨t, ht0, ht1, -, hxm⟩ := ih
        obtain ⟨t', ht'0, ht'_le, hst⟩ := htweedie_smul t ht0 ht1
        refine ⟨t', ht'0, ht'_le.trans hr_lt1.le, fun _ ↦ ht'_le, ?_⟩
        change drgdStep s f (γ m) (x m) = t' • unitCircleBase
        rw [drgdStep_def, hgrad0, map_zero, smul_zero, sub_zero, hxm, hst]
  have hx_ball1 : ∀ k : ℕ, x k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun k ↦ by
    obtain ⟨t, ht0, ht1, -, hxk⟩ := hx_prop k
    rw [Metric.mem_closedBall, dist_zero_right, hxk, norm_smul, Real.norm_of_nonneg ht0,
      norm_unitCircleBase, mul_one]; exact ht1
  obtain ⟨xStar, -, hxStar_cl⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    ).exists_mapClusterPt (f := atTop)
      (Filter.tendsto_principal.mpr (Filter.Eventually.of_forall hx_ball1))
  refine ⟨hμ_prob, hsupp, hε_pos, hscore_approx, ⟨xStar, hxStar_cl⟩, fun z hz_cl hz_mem ↦ ?_⟩
  have hz_ball : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r_max :=
    isClosed_closedBall.mem_of_mapClusterPt hz_cl ((eventually_ge_atTop 1).mono fun k hk ↦ by
      obtain ⟨t, ht0, -, htr, hxk⟩ := hx_prop k
      rw [Metric.mem_closedBall, dist_zero_right, hxk, norm_smul, Real.norm_of_nonneg ht0,
        norm_unitCircleBase, mul_one]; exact htr hk)
  have hz_norm : ‖z‖ ≤ r_max := by simpa [Metric.mem_closedBall, dist_zero_right] using hz_ball
  have hinf_ge : 1 - r_max ≤ Metric.infDist z unitCircle :=
    (Metric.le_infDist unitCircle_nonempty).mpr fun q hq ↦ by
      have hq1 : ‖q‖ = 1 := by simpa [unitCircle_def, Metric.mem_sphere, dist_zero_right] using hq
      rw [dist_eq_norm, ← hq1, norm_sub_rev]
      linarith [abs_norm_sub_norm_le q z, le_abs_self (‖q‖ - ‖z‖)]
  rw [mem_closedTubularNhbd_iff_infDist_le unitCircle_nonempty hε_pos.le] at hz_mem
  dsimp [ε] at hz_mem; linarith

/-- Explicit Fréchet derivative of `Metric.nearestPointProj unitCircle` away from the origin. -/
private lemma hasFDerivAt_nearestPointProj_unitCircle {w₀ : EuclideanSpace ℝ (Fin 2)}
    (hw₀ : w₀ ≠ 0) :
    HasFDerivAt (Metric.nearestPointProj unitCircle)
      (‖w₀‖⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
        ((‖w₀‖ ^ 2)⁻¹ * ‖w₀‖⁻¹) • (innerSL ℝ w₀).smulRight w₀) w₀ := by
  have hw_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀
  have hnsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ w₀) w₀ := by
    have h0 := (hasFDerivAt_id w₀).inner ℝ (hasFDerivAt_id w₀)
    have hfun : (fun t : EuclideanSpace ℝ (Fin 2) ↦ ⟪id t, id t⟫) = fun w ↦ ‖w‖ ^ 2 :=
      funext fun w ↦ real_inner_self_eq_norm_sq w
    rw [hfun] at h0
    refine h0.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [real_inner_comm, two_mul]
  have hn : HasFDerivAt (Norm.norm : EuclideanSpace ℝ (Fin 2) → ℝ)
      (‖w₀‖⁻¹ • innerSL ℝ w₀) w₀ := by
    have hs := hnsq.sqrt (pow_pos hw_pos 2).ne'
    have hfun : (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (‖w‖ ^ 2)) = Norm.norm :=
      funext fun w ↦ Real.sqrt_sq (norm_nonneg w)
    rw [hfun] at hs
    refine hs.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, Real.sqrt_sq hw_pos.le]
    field_simp [hw_pos.ne']
  have hinv : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w‖⁻¹)
      (-(‖w₀‖ ^ 2)⁻¹ • (‖w₀‖⁻¹ • innerSL ℝ w₀)) w₀ :=
    (hasDerivAt_inv hw_pos.ne').comp_hasFDerivAt w₀ hn
  have hev : Metric.nearestPointProj unitCircle =ᶠ[𝓝 w₀] fun w ↦ ‖w‖⁻¹ • w :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds hw₀) fun _ hw ↦ nearestPointProj_unitCircle hw
  refine ((hinv.smul (hasFDerivAt_id w₀)).congr_of_eventuallyEq hev).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul, id_eq]
  rw [sub_eq_add_neg, smul_smul]
  congr 1
  rw [← neg_smul]
  congr 1
  ring

/-- Erratum counterexample for Section 5 Theorem 5 (`iclr2026_conference_camera.tex:609,2472`):
on $\mathbb{S}^1$ with $\tau = 9/20 < 1/2$, $f(x) = -\frac{1}{\omega^2}\cos(\omega x_1)$ has
$\|\nabla f\|_\infty \le 1/\omega$ and $\mathrm{Lip}(\nabla f) \le 1$, yet near $x = \frac{3}{5}e_1$
along the vertical direction $e_2$, $\|\nabla(f \circ \pi)(y) - \nabla(f \circ \pi)(x)\| >
L_0 \|y - x\|$ for the paper's un-repaired smoothness constant `drgdSmoothnessConst`. -/
theorem erratum_drgd_smoothnessConst_twoL :
    ∃ (M_bound : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (C L : ℝ)
      (x y : EuclideanSpace ℝ (Fin 2)),
      0 < M_bound ∧ InManifoldClass 1 3 (9 / 20 : ℝ) M_bound unitCircle ∧
      0 ≤ C ∧ 0 ≤ L ∧ Differentiable ℝ f ∧
      (∀ z, ‖∇ f z‖ ≤ C) ∧ (∀ u v, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖) ∧
      x ∈ tubularNhbd unitCircle (9 / 20 : ℝ) ∧ y ∈ tubularNhbd unitCircle (9 / 20 : ℝ) ∧
      drgdSmoothnessConst unitCircle C L (9 / 20 : ℝ) M_bound * ‖y - x‖ <
        ‖∇ (f ∘ Metric.nearestPointProj unitCircle) y -
          ∇ (f ∘ Metric.nearestPointProj unitCircle) x‖ := by
  obtain ⟨M_bound, hM_pos, hUC⟩ :=
    exists_inManifoldClass_unitCircle (3 : ℕ) (by decide) (τ := (9 / 20 : ℝ))
      (by norm_num) (by norm_num)
  have hM_pos' : (0 : ℝ) < M_bound := hM_pos
  let freq : ℝ := 1000 * (1 + M_bound)
  have hω_pos : 0 < freq := by positivity
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ -(1 / freq ^ 2) * Real.cos (freq * z 1)
  let e₂ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have he₂_norm : ‖e₂‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, e₂]
  have hf_grad : ∀ z : EuclideanSpace ℝ (Fin 2),
      HasGradientAt f (((1 / freq) * Real.sin (freq * z 1)) • e₂) z := fun z ↦ by
    have hcos : HasDerivAt (fun u : ℝ ↦ -(1 / freq ^ 2) * Real.cos (freq * u))
        ((1 / freq) * Real.sin (freq * z 1)) (z 1) :=
      (((Real.hasDerivAt_cos (freq * z 1)).comp (z 1)
        ((hasDerivAt_id (z 1)).const_mul freq)).const_mul (-(1 / freq ^ 2))).congr_deriv
        (by field_simp [hω_pos.ne'])
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hcos.comp_hasFDerivAt z (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt
      ).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, EuclideanSpace.coe_proj, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
      Fin.sum_univ_two, e₂]; norm_num; ring
  have hf_diff : Differentiable ℝ f := fun z ↦ (hf_grad z).differentiableAt
  have hC_bd : ∀ z, ‖∇ f z‖ ≤ 1 / freq := fun z ↦ by
    rw [(hf_grad z).gradient, norm_smul, Real.norm_eq_abs, he₂_norm, mul_one, abs_mul,
      abs_of_pos (by positivity : 0 < 1 / freq)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have hL_bd : ∀ u v, ‖∇ f u - ∇ f v‖ ≤ 1 * ‖u - v‖ := fun u v ↦ by
    rw [(hf_grad u).gradient, (hf_grad v).gradient, ← sub_smul, norm_smul, Real.norm_eq_abs,
      he₂_norm, mul_one, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1 / freq)]
    have hsin : |Real.sin (freq * u 1) - Real.sin (freq * v 1)| ≤ freq * |u 1 - v 1| :=
      (Real.abs_sin_sub_sin_le _ _).trans_eq (by rw [← mul_sub, abs_mul, abs_of_pos hω_pos])
    have hcoord : |u 1 - v 1| ≤ ‖u - v‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) 1
    calc (1 / freq) * |Real.sin (freq * u 1) - Real.sin (freq * v 1)|
        ≤ (1 / freq) * (freq * ‖u - v‖) :=
          mul_le_mul_of_nonneg_left (hsin.trans (mul_le_mul_of_nonneg_left hcoord hω_pos.le))
            (by positivity)
      _ = 1 * ‖u - v‖ := by field_simp [hω_pos.ne']
  let z_curve : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ !₂[3 / 5, t]
  let r_fun : ℝ → ℝ := fun t ↦ Real.sqrt ((3 / 5 : ℝ) ^ 2 + t ^ 2)
  have hr_pos : ∀ t : ℝ, 0 < r_fun t := fun t ↦ Real.sqrt_pos.mpr (by positivity)
  have hr0_eq : r_fun 0 = 3 / 5 := by
    dsimp [r_fun]; rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by norm_num)]
  have hz_norm : ∀ t : ℝ, ‖z_curve t‖ = r_fun t := fun t ↦ by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, z_curve, r_fun, Real.norm_eq_abs, sq_abs]
  have hz_ne0 : ∀ t : ℝ, z_curve t ≠ 0 := fun t h0 ↦ by
    have := congrArg norm h0; rw [hz_norm t, norm_zero] at this; exact (hr_pos t).ne' this
  have hz_tub : ∀ t : ℝ, 0 ≤ t → t < 1 / 5 → z_curve t ∈ tubularNhbd unitCircle (9 / 20 : ℝ) := by
    intro t ht0 ht1
    rw [mem_tubularNhbd_iff_infDist_lt unitCircle_nonempty, unitCircle_def,
      infDist_sphere_zero one_pos, hz_norm t]
    have hr_ge : 3 / 5 ≤ r_fun t := (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 5)).symm.trans_le
      (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t]))
    have hr_le : r_fun t ≤ 1 := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by nlinarith)
    rw [abs_of_nonpos (by linarith)]; linarith
  have hτ_le : ENNReal.ofReal (9 / 20 : ℝ) ≤ Metric.federerReachEdist unitCircle := by
    rw [federerReachEdist_unitCircle]; exact ENNReal.ofReal_le_one.mpr (by norm_num)
  have hz0_grad : ∇ (f ∘ Metric.nearestPointProj unitCircle) (z_curve 0) = 0 := by
    have hπ0 : Metric.nearestPointProj unitCircle (z_curve 0) = unitCircleBase := by
      rw [nearestPointProj_unitCircle (hz_ne0 0), hz_norm 0, hr0_eq]
      ext i; fin_cases i <;> simp [z_curve, unitCircleBase_def]
    change ∇ (fun w ↦ f (Metric.nearestPointProj unitCircle w)) (z_curve 0) = 0
    rw [(hasGradientAt_comp_nearestPointProj hUC (by norm_num) hτ_le
      (hz_tub 0 le_rfl (by norm_num)) (hf_diff _)).2, hπ0,
      (hf_grad unitCircleBase).gradient]
    simp [unitCircleBase_def]
  have hzt_coord1 : ∀ t : ℝ, 0 ≤ t → t < 1 / 5 →
      (∇ (f ∘ Metric.nearestPointProj unitCircle) (z_curve t)) 1 =
        ((1 / freq) * Real.sin (freq * t / r_fun t)) * ((3 / 5 : ℝ) ^ 2 / r_fun t ^ 3) := by
    intro t ht0 ht1
    have hπt : Metric.nearestPointProj unitCircle (z_curve t) = (r_fun t)⁻¹ • z_curve t := by
      rw [nearestPointProj_unitCircle (hz_ne0 t), hz_norm t]
    have hPt : projJacobian unitCircle (z_curve t) =
        (r_fun t)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
          ((r_fun t ^ 2)⁻¹ * (r_fun t)⁻¹) • (innerSL ℝ (z_curve t)).smulRight (z_curve t) := by
      rw [projJacobian_def, ← hz_norm t]
      exact (hasFDerivAt_nearestPointProj_unitCircle (hz_ne0 t)).fderiv
    change (∇ (fun w ↦ f (Metric.nearestPointProj unitCircle w)) (z_curve t)) 1 = _
    rw [(hasGradientAt_comp_nearestPointProj hUC (by norm_num) hτ_le (hz_tub t ht0 ht1)
      (hf_diff _)).2, hPt, hπt, (hf_grad _).gradient]
    simp only [smul_apply, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_two, z_curve, e₂,
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    have hr_sq : r_fun t ^ 2 = (3 / 5 : ℝ) ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
    have hr_ne : r_fun t ≠ 0 := (hr_pos t).ne'
    rw [show freq * ((r_fun t)⁻¹ * t) = freq * t / r_fun t by ring]
    field_simp [hr_ne]; rw [hr_sq]; ring
  let g_val : ℝ → ℝ :=
    fun t ↦ ((1 / freq) * Real.sin (freq * t / r_fun t)) * ((3 / 5 : ℝ) ^ 2 / r_fun t ^ 3)
  have hr_d : HasDerivAt r_fun 0 0 := by
    simpa [r_fun] using ((hasDerivAt_pow 2 (0 : ℝ)).const_add ((3 / 5 : ℝ) ^ 2)).sqrt
      (by norm_num)
  have hg_d : HasDerivAt g_val (25 / 9 : ℝ) 0 := by
    have hnum_d : HasDerivAt (fun t : ℝ ↦ freq * t) freq 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul freq
    have harg_d : HasDerivAt (fun t : ℝ ↦ freq * t / r_fun t) (freq / (3 / 5 : ℝ)) 0 :=
      (hnum_d.div hr_d (by rw [hr0_eq]; norm_num)).congr_deriv (by simp [hr0_eq]; ring)
    have hsin_d :
        HasDerivAt (fun t : ℝ ↦ (1 / freq) * Real.sin (freq * t / r_fun t)) (5 / 3 : ℝ) 0 :=
      (((Real.hasDerivAt_sin (freq * 0 / r_fun 0)).comp 0 harg_d).const_mul (1 / freq)).congr_deriv
        (by simp [hr0_eq]; field_simp [hω_pos.ne'])
    have hpow_d : HasDerivAt (fun t : ℝ ↦ (3 / 5 : ℝ) ^ 2 / r_fun t ^ 3) (0 : ℝ) 0 :=
      ((hasDerivAt_const (0 : ℝ) ((3 / 5 : ℝ) ^ 2)).div (hr_d.pow 3)
        (by simp [hr0_eq])).congr_deriv (by simp)
    exact (hsin_d.mul hpow_d).congr_deriv (by simp [hr0_eq]; ring)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope_zero.mp hg_d) (1 / 4 : ℝ)
      (by norm_num)
  set t : ℝ := min (δ / 2) (1 / 10)
  have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (by norm_num)
  have ht_lt15 : t < 1 / 5 := (min_le_right _ _).trans_lt (by norm_num)
  have hslope_gt : (91 / 36 : ℝ) < g_val t / t := by
    have h1 := hδ_sub (show t ∈ ({(0 : ℝ)}ᶜ : Set ℝ) from ht_pos.ne')
      (by rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
          exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos))
    have hg0 : g_val 0 = 0 := by simp [g_val]
    rw [zero_add, hg0, sub_zero, smul_eq_mul, inv_mul_eq_div, Real.dist_eq, abs_sub_lt_iff] at h1
    linarith
  have hgt_mul : (91 / 36 : ℝ) * t < g_val t := (lt_div_iff₀ ht_pos).mp hslope_gt
  have hnorm_diff_ge : g_val t ≤
      ‖∇ (f ∘ Metric.nearestPointProj unitCircle) (z_curve t) -
        ∇ (f ∘ Metric.nearestPointProj unitCircle) (z_curve 0)‖ := by
    rw [hz0_grad, sub_zero]; dsimp only [g_val]; rw [← hzt_coord1 t ht_pos.le ht_lt15]
    have h1 : |(∇ (f ∘ Metric.nearestPointProj unitCircle) (z_curve t)) 1| ≤
        ‖∇ (f ∘ Metric.nearestPointProj unitCircle) (z_curve t)‖ := by
      simpa [Real.norm_eq_abs] using
        PiLp.norm_apply_le (∇ (f ∘ Metric.nearestPointProj unitCircle) (z_curve t)) 1
    exact (le_abs_self _).trans h1
  have hnorm_zt : ‖z_curve t - z_curve 0‖ = t := by
    rw [show z_curve t - z_curve 0 = t • e₂ by ext i; fin_cases i <;> simp [z_curve, e₂],
      norm_smul, Real.norm_of_nonneg ht_pos.le, he₂_norm, mul_one]
  have hL₀_lt : drgdSmoothnessConst unitCircle (1 / freq) 1 (9 / 20 : ℝ) M_bound < 91 / 36 := by
    rw [drgdSmoothnessConst_def, invReach_unitCircle]
    have h1 : 2 * (3 * 1 + (9 / 20 : ℝ) * M_bound) + 1 < 7 * (1 + M_bound) := by linarith
    have h2 : (1 / freq) * (7 * (1 + M_bound)) = 7 / 1000 := by
      dsimp [freq]; field_simp [(by positivity : 1 + M_bound ≠ 0)]
    nlinarith
  refine ⟨M_bound, f, 1 / freq, 1, z_curve 0, z_curve t, hM_pos', hUC, by positivity, zero_le_one,
    hf_diff, hC_bd, hL_bd, hz_tub 0 le_rfl (by norm_num), hz_tub t ht_pos.le ht_lt15, ?_⟩
  rw [hnorm_zt]
  have hmul_lt := mul_lt_mul_of_pos_right hL₀_lt ht_pos
  linarith

/-- Erratum counterexample for Section 5 Theorem 5 (`iclr2026_conference_camera.tex:2481`):
on $M = S(0, 100) \subseteq \mathbb{R}^2$ ($\tau_{\mathcal{M}} = 100$) with $f(z) = z_1$
($\|\nabla f\|_\infty \le 1$, $\mathrm{Lip}(\nabla f) = 0$) and small $\tau > 0$, there exist
$x, y \in M$ with `segment ℝ x y ⊆ tubularNhbd M τ` such that
`drgdSmoothnessConst M 1 0 τ M_bound * ‖y - x‖` is strictly less than
`|f (Metric.nearestPointProj M y) - f (Metric.nearestPointProj M x)|`, refuting the proof's claim
that $f \circ \pi$ is $L_0$-Lipschitz on $\mathcal{T}(\tau)$. -/
theorem erratum_drgd_lip_comp_gt_L0 :
    ∃ (M : Set (EuclideanSpace ℝ (Fin 2))) (M_bound τ C L : ℝ)
      (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x y : EuclideanSpace ℝ (Fin 2)),
      0 < M_bound ∧ 0 < τ ∧ ENNReal.ofReal (2 * τ) < Metric.federerReachEdist M ∧
      InManifoldClass 1 3 τ M_bound M ∧
      0 ≤ C ∧ 0 ≤ L ∧ Differentiable ℝ f ∧
      (∀ z, ‖∇ f z‖ ≤ C) ∧ (∀ u v, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖) ∧
      segment ℝ x y ⊆ tubularNhbd M τ ∧
      drgdSmoothnessConst M C L τ M_bound * ‖y - x‖ <
        |f (Metric.nearestPointProj M y) - f (Metric.nearestPointProj M x)| := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let R : ℝ := 100
  let M : Set E2 := Metric.sphere 0 R
  have hR_pos : (0 : ℝ) < R := by norm_num
  have hM_ne : M.Nonempty := ⟨R • unitCircleBase, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hR_pos.le,
      norm_unitCircleBase, mul_one]⟩
  have hM_comp : IsCompact M := isCompact_sphere 0 R
  have hM_reach : Metric.federerReachEdist M = ENNReal.ofReal R :=
    Metric.federerReachEdist_sphere (c := (0 : E2)) hR_pos
  have hM_emb : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E2) 3 1 M := by
    let g : E2 → ℝ := fun z ↦ ‖z‖ ^ 2
    have hpre : M = g ⁻¹' {(R ^ 2 : ℝ)} := by
      ext z; simp only [M, Metric.mem_sphere, dist_zero_right, mem_preimage, mem_singleton_iff, g]
      exact ⟨fun h ↦ by rw [h], fun h ↦ by nlinarith [norm_nonneg z]⟩
    have hreg : TauCeti.IsRegularValue 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) g (R ^ 2) := by
      rw [TauCeti.isRegularValue_iff]; intro z hz
      rw [TauCeti.isRegularPoint_iff_surjective_fderiv]
      have hdf : HasFDerivAt g ((2 : ℝ) • innerSL ℝ z) z := by
        have h0 := (hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)
        have hfun : (fun t : E2 ↦ ⟪id t, id t⟫) = g := funext fun w ↦ real_inner_self_eq_norm_sq w
        rw [hfun] at h0
        refine h0.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
        simp [real_inner_comm, two_mul]
      rw [hdf.fderiv]; intro s; refine ⟨(s / (2 * R ^ 2)) • z, ?_⟩
      simp only [smul_apply, innerSL_apply_apply, real_inner_smul_right, real_inner_self_eq_norm_sq]
      change 2 * (s / (2 * R ^ 2) * g z) = s
      rw [show g z = R ^ 2 from hz]; field_simp [hR_pos.ne']
    have htop_emb := Manifold.isEmbeddedSubmanifold_preimage_regularValue
      (I := 𝓘(ℝ, E2)) (J := 𝓘(ℝ, ℝ)) (r := ⊤) (by simp)
      (contDiff_norm_sq (𝕜 := ℝ) (n := ⊤)).contMDiff BoundarylessManifold.isInteriorPoint hreg
      (by simp [E2])
    have hdim_eq : Module.finrank ℝ E2 - Module.finrank ℝ ℝ = 1 := by simp [E2]
    have hmono := Manifold.isEmbeddedSubmanifold_mono_regularity (r' := (3 : WithTop ℕ∞))
      (by norm_num) htop_emb
    rwa [← hpre, hdim_eq] at hmono
  have hR_edist : ENNReal.ofReal 0 < Metric.federerReachEdist M := by
    rw [hM_reach, ENNReal.ofReal_zero]; exact ENNReal.ofReal_pos.mpr hR_pos
  obtain ⟨M_bound, hMb_pos, hM0⟩ := exists_inManifoldClass_of_isCompact hM_ne hM_comp hM_emb
    (by norm_num : 2 ≤ 3) le_rfl hR_edist
  let τ : ℝ := min 1 (1 / (100 * M_bound))
  have hτ_pos : 0 < τ := lt_min zero_lt_one (div_pos one_pos (by positivity))
  have hτ_M : τ * M_bound ≤ 1 / 100 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hMb_pos.le).trans_eq
      (by field_simp [hMb_pos.ne'])
  have h2τ_lt : ENNReal.ofReal (2 * τ) < Metric.federerReachEdist M := by
    rw [hM_reach]
    exact (ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr
      (by dsimp [R]; linarith [min_le_left (1 : ℝ) (1 / (100 * M_bound))])
  have hτ_lt : ENNReal.ofReal τ < Metric.federerReachEdist M :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt h2τ_lt
  have hM_τ : InManifoldClass 1 3 τ M_bound M :=
    ⟨hM0.1, hM0.2.1, hM0.2.2.1, hτ_pos.le, hτ_lt, hM0.2.2.2.2.2⟩
  have hinv_reach : invReach M = 1 / 100 := by
    rw [invReach_eq_inv_federerReach, Metric.federerReach_def, hM_reach,
      ENNReal.toReal_ofReal hR_pos.le]; norm_num [R]
  have hL₀_le : drgdSmoothnessConst M 1 0 τ M_bound ≤ 72 / 100 := by
    rw [drgdSmoothnessConst_def, hinv_reach]; linarith
  let f : E2 → ℝ := fun z ↦ z 1
  have he₂_norm : ‖(!₂[0, 1] : E2)‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  have hf_diff : Differentiable ℝ f := fun z ↦ (hasGradientAt_coord1_e2 z).differentiableAt
  have hC_bd : ∀ z, ‖∇ f z‖ ≤ 1 := fun z ↦ by
    rw [(hasGradientAt_coord1_e2 z).gradient, he₂_norm]
  have hL_bd : ∀ u v, ‖∇ f u - ∇ f v‖ ≤ 0 * ‖u - v‖ := fun u v ↦ by
    rw [(hasGradientAt_coord1_e2 u).gradient, (hasGradientAt_coord1_e2 v).gradient, sub_self,
      norm_zero, zero_mul]
  let t : ℝ := min (1 / 4) (τ / 500)
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le14 : t ≤ 1 / 4 := min_le_left _ _
  have ht_le_τ : t ≤ τ / 500 := min_le_right _ _
  let den : ℝ := 1 + t ^ 2
  have hden_pos : 0 < den := by positivity
  have hden_ge1 : 1 ≤ den := by dsimp [den]; linarith [sq_nonneg t]
  have hden_le : den ≤ 17 / 16 := by dsimp [den]; nlinarith
  let x : E2 := !₂[R, 0]
  let y : E2 := !₂[R * (1 - t ^ 2) / den, R * (2 * t) / den]
  have hxM : x ∈ M := by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, x, R]
  have hyM : y ∈ M := by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have hy0 : y 0 = R * (1 - t ^ 2) / den := rfl
    have hy1 : y 1 = R * (2 * t) / den := rfl
    rw [hy0, hy1]
    have hsq : (R * (1 - t ^ 2) / den) ^ 2 + (R * (2 * t) / den) ^ 2 = R ^ 2 := by
      dsimp [den, R]; field_simp [hden_pos.ne']; ring
    rw [hsq, Real.sqrt_sq hR_pos.le]
  have hyx_sq : ‖y - x‖ ^ 2 = (200 * t) ^ 2 / den := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have h0 : (y - x) 0 = R * (1 - t ^ 2) / den - R := rfl
    have h1 : (y - x) 1 = R * (2 * t) / den - 0 := rfl
    rw [h0, h1]
    dsimp [den, R]; field_simp [hden_pos.ne']; ring
  have hyx_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr fun h0 ↦ by
    have hsq0 : ‖y - x‖ ^ 2 = 0 := by rw [h0, norm_zero, sq, mul_zero]
    rw [hyx_sq] at hsq0
    have hnum0 : (200 * t) ^ 2 = 0 := (div_eq_zero_iff.mp hsq0).resolve_right hden_pos.ne'
    linarith [sq_pos_of_pos (by positivity : 0 < 200 * t)]
  have hyx_le : ‖y - x‖ ≤ 200 * t := by
    have h1 : ‖y - x‖ ^ 2 ≤ (200 * t) ^ 2 := hyx_sq ▸ div_le_self (sq_nonneg _) hden_ge1
    nlinarith [norm_nonneg (y - x)]
  have hseg : segment ℝ x y ⊆ tubularNhbd M τ := fun w hw ↦ by
    rw [mem_tubularNhbd_iff_infDist_lt hM_ne]
    have h1 : Metric.infDist w M ≤ Metric.infDist x M + ‖y - x‖ :=
      (Metric.infDist_le_infDist_add_dist (x := w) (y := x) (s := M)).trans
        (add_le_add le_rfl (dist_left_le_of_mem_segment hw))
    have h2 : Metric.infDist x M = 0 := Metric.infDist_zero_of_mem hxM
    linarith
  have hdiff_ge : (16 / 17 : ℝ) * ‖y - x‖ ≤
      |f (Metric.nearestPointProj M y) - f (Metric.nearestPointProj M x)| := by
    rw [Metric.nearestPointProj_of_mem hyM, Metric.nearestPointProj_of_mem hxM]
    have hfyx : f y - f x = 200 * t / den := by simp [f, y, x, R]; ring
    rw [hfyx, abs_of_pos (by positivity)]
    have hmul : (16 / 17 : ℝ) * ‖y - x‖ ≤ (16 / 17 : ℝ) * (200 * t) := by linarith
    have hdiv : (16 / 17 : ℝ) * (200 * t) ≤ 200 * t / den := by
      rw [le_div_iff₀ hden_pos]; nlinarith
    exact hmul.trans hdiv
  refine ⟨M, M_bound, τ, 1, 0, f, x, y, hMb_pos, hτ_pos, h2τ_lt, hM_τ, zero_le_one, le_rfl,
    hf_diff, hC_bd, hL_bd, hseg, ?_⟩
  have hmul_lt := mul_le_mul_of_nonneg_right hL₀_le (norm_nonneg (y - x))
  linarith

end ErrataCounterexamples

/-! ### 6. Unconditional Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Unconditional joint non-vacuity witness for `discretizedLanding_mem_tubularNhbd` on
$\mathbb{S}^1 \subseteq \mathbb{R}^2$ starting from $x_0 = \frac{17}{16} e_1 \in
\mathcal{T}(1/4) \setminus \mathbb{S}^1$ with $f(z) = z_1$, $s = \pi$, $\eta = 1$, and
constant step size $\gamma = \gamma_{\mathrm{tubular}}(1, 1/32, 1/4, 1) > 0$. -/
theorem discretizedLanding_mem_tubularNhbd_witness_unitCircle :
    ∃ (M_bound τ ε η C : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (γ : ℕ → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 2)),
      0 < M_bound ∧ InManifoldClass 1 3 τ M_bound unitCircle ∧
      0 < τ ∧ ENNReal.ofReal (2 * τ) < Metric.federerReachEdist unitCircle ∧
      0 < η ∧ 0 < C ∧ 0 < ε ∧ ε ≤ η * τ / (2 * (C + η)) ∧
      ProjUniformApprox unitCircle τ ε s ∧
      (∀ y ∈ tubularNhbd unitCircle τ, ‖∇ f (s y)‖ ≤ C) ∧
      (∀ k, 0 < γ k ∧ γ k ∈ Set.Icc 0 (tubularStepBound C ε τ η)) ∧
      x₀ ∈ tubularNhbd unitCircle τ ∧ x₀ ∉ unitCircle ∧
      ∀ k : ℕ, discretizedLandingIterates s f η γ x₀ k ∈ tubularNhbd unitCircle τ := by
  obtain ⟨M_bound, hMb_pos, hUC⟩ :=
    exists_inManifoldClass_unitCircle 3 (by decide) (τ := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 1
  have he₂_norm : ‖(!₂[0, 1] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  let s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := Metric.nearestPointProj unitCircle
  have hs : ProjUniformApprox unitCircle (1 / 4 : ℝ) (1 / 32 : ℝ) s := fun z _ ↦
    ⟨by simp [s], by rw [projJacobian_def, sub_self, norm_zero]; norm_num⟩
  have h2τ_lt : ENNReal.ofReal (2 * (1 / 4 : ℝ)) < Metric.federerReachEdist unitCircle := by
    rw [federerReachEdist_unitCircle]; exact ENNReal.ofReal_lt_one.mpr (by norm_num)
  have hγ_pos : 0 < tubularStepBound 1 (1 / 32 : ℝ) (1 / 4 : ℝ) 1 := by
    rw [tubularStepBound_def]; norm_num
  let γ : ℕ → ℝ := fun _ ↦ tubularStepBound 1 (1 / 32 : ℝ) (1 / 4 : ℝ) 1
  let x₀ : EuclideanSpace ℝ (Fin 2) := (17 / 16 : ℝ) • unitCircleBase
  have hx₀_tub : x₀ ∈ tubularNhbd unitCircle (1 / 4 : ℝ) := by
    rw [mem_tubularNhbd_iff_infDist_lt unitCircle_nonempty,
      infDist_smul_unitCircleBase (by norm_num)]; norm_num
  have hx₀_not : x₀ ∉ unitCircle := fun h ↦ by
    have h0 := Metric.infDist_zero_of_mem h
    rw [infDist_smul_unitCircleBase (by norm_num)] at h0; norm_num at h0
  refine ⟨M_bound, 1 / 4, 1 / 32, 1, 1, f, s, γ, x₀, hMb_pos, hUC, by norm_num, h2τ_lt,
    one_pos, one_pos, by norm_num, by norm_num, hs,
    fun y _ ↦ by rw [(hasGradientAt_coord1_e2 (s y)).gradient, he₂_norm],
    fun _ ↦ ⟨hγ_pos, hγ_pos.le, le_rfl⟩, hx₀_tub, hx₀_not, ?_⟩
  exact discretizedLanding_mem_tubularNhbd hUC (by norm_num) (by norm_num) h2τ_lt one_pos
    zero_le_one (by norm_num) (by norm_num) f hs
    (fun y _ ↦ by rw [(hasGradientAt_coord1_e2 (s y)).gradient, he₂_norm])
    (fun _ ↦ ⟨hγ_pos.le, le_rfl⟩) hx₀_tub

/-- Unconditional joint non-vacuity witness for `drgd_convergence_of_projUniformApprox` and
`drgd_convergence_of_projUniformApproxStrict` on $\mathbb{S}^1 \subseteq \mathbb{R}^2$ starting
from $x_0 = \frac{17}{16} e_1 \in \mathcal{T}(1/8) \setminus \mathbb{S}^1$ with $f(z) = z_1$,
$s = \pi$, $C = 1$, $L = 1$, $D = 2$, and constant step size $\gamma_k = \gamma_{\min} > 0$. -/
theorem drgd_convergence_witness_unitCircle :
    ∃ (M_bound τ C L D ε' γ_min γ_max : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (γ : ℕ → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 2)),
      0 < M_bound ∧ InManifoldClass 1 3 τ M_bound unitCircle ∧
      0 < τ ∧ ENNReal.ofReal (2 * τ) < Metric.federerReachEdist unitCircle ∧
      0 < C ∧ 0 < L ∧ 0 < D ∧ 0 < ε' ∧ ε' ≤ τ / 2 ∧
      DifferentiableOn ℝ f (tubularNhbd unitCircle τ) ∧
      (∀ y ∈ tubularNhbd unitCircle τ, ‖∇ f y‖ ≤ C) ∧
      (∀ x ∈ tubularNhbd unitCircle τ, ∀ y ∈ tubularNhbd unitCircle τ,
        ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖) ∧
      (∀ y ∈ tubularNhbd unitCircle τ, |f y| ≤ D) ∧
      ProjUniformApproxStrict unitCircle τ ε' s ∧
      0 < γ_min ∧ γ_min ≤ γ_max ∧
      γ_max * drgdSmoothnessConstRepaired unitCircle C L τ M_bound < 2 ∧
      γ_max * (C * (4 + τ)) < τ ∧
      (∀ k, γ k ∈ Set.Icc γ_min γ_max) ∧
      x₀ ∈ tubularNhbd unitCircle (τ / 2) ∧ x₀ ∉ unitCircle ∧
      (∀ k ≥ 1, drgdIterates s f γ x₀ k ∈ tubularNhbd unitCircle ε') ∧
      drgdStationarityBounds unitCircle f C L D ε' γ_min γ_max
        (drgdSmoothnessConstRepaired unitCircle C L τ M_bound) (drgdIterates s f γ x₀) := by
  obtain ⟨M_bound, hMb_pos, hUC⟩ :=
    exists_inManifoldClass_unitCircle 3 (by decide) (τ := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 1
  have he₂_norm : ‖(!₂[0, 1] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  have hf_diff : DifferentiableOn ℝ f (tubularNhbd unitCircle (1 / 4 : ℝ)) := fun z _ ↦
    (hasGradientAt_coord1_e2 z).differentiableAt.differentiableWithinAt
  have hC : ∀ y ∈ tubularNhbd unitCircle (1 / 4 : ℝ), ‖∇ f y‖ ≤ 1 := fun y _ ↦ by
    rw [(hasGradientAt_coord1_e2 y).gradient, he₂_norm]
  have hL : ∀ x ∈ tubularNhbd unitCircle (1 / 4 : ℝ),
      ∀ y ∈ tubularNhbd unitCircle (1 / 4 : ℝ), ‖∇ f x - ∇ f y‖ ≤ 1 * ‖x - y‖ := fun x _ y _ ↦ by
    rw [(hasGradientAt_coord1_e2 x).gradient, (hasGradientAt_coord1_e2 y).gradient, sub_self,
      norm_zero, one_mul]; exact norm_nonneg _
  have hD : ∀ y ∈ tubularNhbd unitCircle (1 / 4 : ℝ), |f y| ≤ 2 := fun y hy ↦ by
    obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.mp
      ((tubularNhbd_eq_biUnion_ball unitCircle (1 / 4)).subset hy)
    have hp1 : ‖p‖ = 1 := by simpa [unitCircle_def, Metric.mem_sphere, dist_zero_right] using hp
    have hyp1 : ‖y - p‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hyp
    have hy2 : ‖y‖ ≤ 2 := calc
      ‖y‖ = ‖(y - p) + p‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - p‖ + ‖p‖ := norm_add_le _ _
      _ ≤ 2 := by linarith
    have h1 : |f y| ≤ ‖y‖ := by simpa [f, Real.norm_eq_abs] using PiLp.norm_apply_le y 1
    exact h1.trans hy2
  let s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := Metric.nearestPointProj unitCircle
  have hs : ProjUniformApproxStrict unitCircle (1 / 4 : ℝ) (1 / 16 : ℝ) s := fun z _ ↦
    ⟨by simp [s], by rw [projJacobian_def, sub_self, norm_zero]; norm_num⟩
  have h2τ_lt : ENNReal.ofReal (2 * (1 / 4 : ℝ)) < Metric.federerReachEdist unitCircle := by
    rw [federerReachEdist_unitCircle]; exact ENNReal.ofReal_lt_one.mpr (by norm_num)
  let L₀ : ℝ := drgdSmoothnessConstRepaired unitCircle 1 1 (1 / 4 : ℝ) M_bound
  have hL₀_pos : 0 < L₀ := by
    have := invReach_nonneg unitCircle; dsimp [L₀]; rw [drgdSmoothnessConstRepaired_def]; positivity
  let γ_star : ℝ := (1 / 2 : ℝ) * min (2 / L₀) ((1 / 4 : ℝ) / (1 * (4 + 1 / 4)))
  have hγ_pos : 0 < γ_star := by positivity
  have hγ_L₀ : γ_star * L₀ < 2 := calc
    γ_star * L₀ = ((1 / 2 : ℝ) * min (2 / L₀) ((1 / 4 : ℝ) / (1 * (4 + 1 / 4)))) * L₀ := rfl
    _ ≤ ((1 / 2 : ℝ) * (2 / L₀)) * L₀ := by gcongr; exact min_le_left _ _
    _ = 1 := by field_simp [hL₀_pos.ne']
    _ < 2 := by norm_num
  have hγ_τ : γ_star * (1 * (4 + 1 / 4 : ℝ)) < 1 / 4 := calc
    γ_star * (1 * (4 + 1 / 4 : ℝ))
        = ((1 / 2 : ℝ) * min (2 / L₀) ((1 / 4 : ℝ) / (1 * (4 + 1 / 4)))) *
            (1 * (4 + 1 / 4 : ℝ)) := rfl
    _ ≤ ((1 / 2 : ℝ) * ((1 / 4 : ℝ) / (1 * (4 + 1 / 4)))) * (1 * (4 + 1 / 4 : ℝ)) := by
          gcongr; exact min_le_right _ _
    _ = 1 / 8 := by norm_num
    _ < 1 / 4 := by norm_num
  let γ : ℕ → ℝ := fun _ ↦ γ_star
  let x₀ : EuclideanSpace ℝ (Fin 2) := (17 / 16 : ℝ) • unitCircleBase
  have hx₀_tub : x₀ ∈ tubularNhbd unitCircle ((1 / 4 : ℝ) / 2) := by
    rw [mem_tubularNhbd_iff_infDist_lt unitCircle_nonempty,
      infDist_smul_unitCircleBase (by norm_num)]; norm_num
  have hx₀_not : x₀ ∉ unitCircle := fun h ↦ by
    have h0 := Metric.infDist_zero_of_mem h
    rw [infDist_smul_unitCircleBase (by norm_num)] at h0; norm_num at h0
  obtain ⟨hconv1, hstat⟩ := drgd_convergence_of_projUniformApproxStrict hUC (by norm_num)
    (by norm_num) h2τ_lt zero_le_one zero_le_one (by norm_num) (by norm_num) (by norm_num)
    hf_diff hC hL hD hs hγ_pos le_rfl hγ_L₀ hγ_τ (fun _ ↦ ⟨le_rfl, le_rfl⟩) hx₀_tub
  exact ⟨M_bound, 1 / 4, 1, 1, 2, 1 / 16, γ_star, γ_star, f, s, γ, x₀, hMb_pos, hUC,
    by norm_num, h2τ_lt, one_pos, one_pos, by norm_num, by norm_num, by norm_num,
    hf_diff, hC, hL, hD, hs, hγ_pos, le_rfl, hγ_L₀, hγ_τ, fun _ ↦ ⟨le_rfl, le_rfl⟩,
    hx₀_tub, hx₀_not, fun k hk ↦ (hconv1 k hk).1, hstat⟩

end NonVacuityWitnesses

end

end Papers.arxiv_2509_23357
