module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuheng Li, Quanquan Gu, "Variance-Aware
   Feel-Good Thompson Sampling for Contextual Bandits", arXiv:2511.02123 (v1),
   https://arxiv.org/abs/2511.02123. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2511_02123.LinearBandits
public import Papers.arxiv_2511_02123.LogPartitionBound

import PaperLib.MeasureTheory.Geometric.SubspaceBall
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Linear Contextual Bandit Covering Nets and Unit-Ball Prior Mass Bounds

Finite $\varepsilon$-net covering-number bounds and normalized Lebesgue unit-ball prior mass
lower bounds for $d$-dimensional linear contextual bandits from Xuheng Li and Quanquan Gu,
*Variance-Aware Feel-Good Thompson Sampling for Contextual Bandits* (`arXiv:2511.02123v1`).

## Main declarations

* `Papers.arxiv_2511_02123.linear_eps_net_exists`,
  `Papers.arxiv_2511_02123.linear_reward_eps_net_exists`: finite $\varepsilon$-nets for
  $\Theta \subseteq \overline{B}(0, 1) \subset \mathbb{R}^d$ and the induced linear reward class
  $\mathcal{F}_d^{\mathrm{lin}}$ with cardinality at most $(1 + 2/\varepsilon)^d$ and
  $\log |\mathcal{N}| \le d \log(1 + 2/\varepsilon)$ (Section 5, Remark 5.5).
* `Papers.arxiv_2511_02123.unitBallUniformMeasure`,
  `Papers.arxiv_2511_02123.isProbabilityMeasure_unitBallUniformMeasure`: normalized uniform
  Lebesgue probability measure on $\overline{B}(0, 1) \subset \mathbb{R}^d$.
* `Papers.arxiv_2511_02123.linearUnitBallMap`,
  `Papers.arxiv_2511_02123.measurable_linearUnitBallMap`,
  `Papers.arxiv_2511_02123.linearUnitBallPrior`,
  `Papers.arxiv_2511_02123.isProbabilityMeasure_linearUnitBallPrior`: measurable parametrization
  $\theta \mapsto f_\theta$ and pushforward prior $p_0$ on
  $\mathcal{F}_d^{\mathrm{lin}}(\overline{B}(0, 1))$ without measurability hypotheses on
  $\mathcal{X}$, $\mathcal{A}$, or $\phi$.
* `Papers.arxiv_2511_02123.measurableSet_supNormBall_of_countable`: measurability of
  `supNormBall f_star δ` under `[Countable (𝒳 × 𝒜)]`.
* `Papers.arxiv_2511_02123.linearUnitBallPrior_supNormBall_ge`,
  `Papers.arxiv_2511_02123.neg_log_linearUnitBallPrior_supNormBall_le`,
  `Papers.arxiv_2511_02123.logPartitionMax_le_linearUnitBallPrior`,
  `Papers.arxiv_2511_02123.logPartitionMax_le_linearUnitBallPrior_of_countable`: prior mass
  lower bound $p_0(\mathcal{F}_\delta(f_*)) \ge (\delta / 2)^d$, negative log-mass upper bound
  $\log(1 / p_0(\mathcal{F}_\delta(f_*))) \le d \log(2 / \delta)$, and resulting horizon
  log-partition envelope bound $Z \le \max\{1, d \log(2 / \delta) + \alpha / 2 + c / \sqrt{T}\}$
  (Appendix B, Lemma B.3, line 669). Since requiring $f_\theta \in [0, 1]$ on the full
  symmetric unit ball $\overline{B}(0, 1)$ would force $\phi \equiv 0$,
  `logPartitionMax_le_linearUnitBallPrior` establishes the log-partition bound directly under
  unit-norm features `∀ z, ‖phi z‖ ≤ 1` (hence $|f_\theta(z)| \le 1$).

## Source correspondence

* `camera_ready.tex`:
  * Section 5, Remark 5.5 (lines 375–377): `linear_eps_net_exists`,
    `linear_reward_eps_net_exists`.
  * Appendix B, Lemma B.3 (line 669): `unitBallUniformMeasure`, `linearUnitBallMap`,
    `linearUnitBallPrior`, `linearUnitBallPrior_supNormBall_ge`,
    `neg_log_linearUnitBallPrior_supNormBall_le`, `logPartitionMax_le_linearUnitBallPrior`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_02123

open InformationTheory MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

/-! ### Finite `ε`-Nets for Linear Contextual Bandits -/

section LinearEpsNet

variable {𝒳 𝒜 : Type*} {d : ℕ}

/-- Existence and logarithmic cardinality bound for a finite `ε`-net inside any nonempty
parameter set `Θ ⊆ Metric.closedBall 0 1` in `EuclideanSpace ℝ (Fin d)`, together with uniform
approximation of linear rewards under unit-norm features `∀ z, ‖phi z‖ ≤ 1`. -/
theorem linear_eps_net_exists {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘ : Θ ⊆ Metric.closedBall 0 1) (hΘ_ne : Θ.Nonempty)
    (phi : 𝒳 × 𝒜 → EuclideanSpace ℝ (Fin d)) (hphi : ∀ z : 𝒳 × 𝒜, ‖phi z‖ ≤ 1)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin d)),
      (N : Set (EuclideanSpace ℝ (Fin d))) ⊆ Θ ∧ N.Nonempty ∧
      (∀ θ ∈ Θ, ∃ θ' ∈ N,
        ‖θ - θ'‖ ≤ (ε : ℝ) ∧
        ∀ z : 𝒳 × 𝒜, |linRewardFn phi θ z - linRewardFn phi θ' z| ≤ (ε : ℝ)) ∧
      (N.card : ℝ) ≤ (1 + 2 / (ε : ℝ)) ^ d ∧
      Real.log (N.card : ℝ) ≤ (d : ℝ) * Real.log (1 + 2 / (ε : ℝ)) := by
  obtain ⟨N, hN_sub, hN_cov, hN_card⟩ :=
    TauCeti.exists_finset_isCover_of_subset_closedBall (r := (1 : ℝ≥0)) hε.ne'
      (by simpa using hΘ)
  rw [finrank_euclideanSpace_fin, NNReal.coe_one, mul_one] at hN_card
  obtain ⟨θ₀, hθ₀⟩ := hΘ_ne
  obtain ⟨θ₀', hθ₀', _⟩ := hN_cov hθ₀
  have hN_ne : N.Nonempty := ⟨θ₀', hθ₀'⟩
  have hN_pos : (0 : ℝ) < (N.card : ℝ) := Nat.cast_pos.mpr hN_ne.card_pos
  have hlog : Real.log (N.card : ℝ) ≤ (d : ℝ) * Real.log (1 + 2 / (ε : ℝ)) := by
    have hle := Real.log_le_log hN_pos hN_card
    rwa [Real.log_pow] at hle
  refine ⟨N, hN_sub, hN_ne, fun θ hθ ↦ ?_, hN_card, hlog⟩
  obtain ⟨θ', hθ', hdist⟩ := hN_cov hθ
  have hnorm : ‖θ - θ'‖ ≤ (ε : ℝ) := by
    have hed : edist θ θ' ≤ (ε : ℝ≥0) := hdist
    rwa [edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg ε), dist_eq_norm] at hed
  refine ⟨θ', hθ', hnorm, fun z ↦ ?_⟩
  rw [linRewardFn_def, linRewardFn_def, ← inner_sub_left, ← Real.norm_eq_abs]
  exact (norm_inner_le_norm (θ - θ') (phi z)).trans
    ((mul_le_mul_of_nonneg_left (hphi z) (norm_nonneg _)).trans (by linarith))

/-- Finite `ε`-net in the induced linear reward function class `linRewardClass Θ phi` with
logarithmic cardinality at most `d * log (1 + 2 / ε)`. -/
theorem linear_reward_eps_net_exists {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘ : Θ ⊆ Metric.closedBall 0 1) (hΘ_ne : Θ.Nonempty)
    (phi : 𝒳 × 𝒜 → EuclideanSpace ℝ (Fin d)) (hphi : ∀ z : 𝒳 × 𝒜, ‖phi z‖ ≤ 1)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ S : Finset (𝒳 × 𝒜 → ℝ),
      S.Nonempty ∧ (S : Set (𝒳 × 𝒜 → ℝ)) ⊆ linRewardClass Θ phi ∧
      (∀ f ∈ linRewardClass Θ phi, ∃ g ∈ S, ∀ z : 𝒳 × 𝒜, |f z - g z| ≤ (ε : ℝ)) ∧
      (S.card : ℝ) ≤ (1 + 2 / (ε : ℝ)) ^ d ∧
      Real.log (S.card : ℝ) ≤ (d : ℝ) * Real.log (1 + 2 / (ε : ℝ)) := by
  classical
  obtain ⟨N, hN_sub, hN_ne, hN_cov, hN_card, hN_log⟩ :=
    linear_eps_net_exists hΘ hΘ_ne phi hphi hε
  let S : Finset (𝒳 × 𝒜 → ℝ) := N.image (linRewardFn phi)
  have hS_ne : S.Nonempty := hN_ne.image (linRewardFn phi)
  have hS_card_le : (S.card : ℝ) ≤ (N.card : ℝ) := Nat.cast_le.mpr Finset.card_image_le
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  refine ⟨S, hS_ne, ?_, ?_, hS_card_le.trans hN_card,
    (Real.log_le_log hS_pos hS_card_le).trans hN_log⟩
  · intro g hg
    obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hg)
    exact mem_linRewardClass_iff.mpr ⟨θ, hN_sub hθ, rfl⟩
  · intro f hf
    obtain ⟨θ, hθ, rfl⟩ := mem_linRewardClass_iff.mp hf
    obtain ⟨θ', hθ', _, hclose⟩ := hN_cov θ hθ
    exact ⟨linRewardFn phi θ', Finset.mem_image_of_mem _ hθ', hclose⟩

end LinearEpsNet

/-! ### Normalized Uniform Unit-Ball Prior and `supNormBall` Mass Lower Bound -/

section UnitBallPrior

/-- Normalized uniform Lebesgue probability measure on the closed unit Euclidean ball
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1`. -/
noncomputable def unitBallUniformMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ •
    volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)

/-- Unfolding lemma for `unitBallUniformMeasure`. -/
theorem unitBallUniformMeasure_def (d : ℕ) :
    unitBallUniformMeasure d =
      (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ •
        volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rfl

/-- `unitBallUniformMeasure d` is a probability measure for every dimension `d : ℕ`. -/
theorem isProbabilityMeasure_unitBallUniformMeasure (d : ℕ) :
    IsProbabilityMeasure (unitBallUniformMeasure d) := by
  refine ⟨?_⟩
  rw [unitBallUniformMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  have hvol : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) =
      ENNReal.ofReal (EuclideanSpace.unitBallVolume d * (1 : ℝ) ^ d) :=
    EuclideanSpace.volume_closedBall_eq_ofReal d zero_le_one
  have hpos : 0 < volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [hvol, ENNReal.ofReal_pos]
    exact mul_pos (EuclideanSpace.unitBallVolume_pos d) (by norm_num)
  have htop : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ := by
    rw [hvol]
    exact ENNReal.ofReal_ne_top
  exact ENNReal.inv_mul_cancel hpos.ne' htop

/-- Measurable parametrization mapping `EuclideanSpace ℝ (Fin d)` into the unit-ball linear
reward class `linRewardClass (Metric.closedBall 0 1) phi`, clamping points outside the unit ball
to `linRewardFn phi 0`. -/
noncomputable def linearUnitBallMap {𝒳 𝒜 : Type*} (d : ℕ)
    (phi : 𝒳 × 𝒜 → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →
      linRewardClass (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) phi := by
  classical
  exact fun θ ↦
    if h : θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 then
      ⟨linRewardFn phi θ, mem_linRewardClass_iff.mpr ⟨θ, h, rfl⟩⟩
    else
      ⟨linRewardFn phi 0,
        mem_linRewardClass_iff.mpr ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩⟩

/-- Evaluation of `linearUnitBallMap` on points inside the closed unit ball. -/
theorem linearUnitBallMap_apply_of_mem {𝒳 𝒜 : Type*} (d : ℕ)
    (phi : 𝒳 × 𝒜 → EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    linearUnitBallMap d phi θ =
      ⟨linRewardFn phi θ, mem_linRewardClass_iff.mpr ⟨θ, hθ, rfl⟩⟩ := by
  classical
  dsimp only [linearUnitBallMap]
  split_ifs
  rfl

/-- Evaluation of `linearUnitBallMap` on points outside the closed unit ball. -/
theorem linearUnitBallMap_apply_of_notMem {𝒳 𝒜 : Type*} (d : ℕ)
    (phi : 𝒳 × 𝒜 → EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    linearUnitBallMap d phi θ =
      ⟨linRewardFn phi 0,
        mem_linRewardClass_iff.mpr ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩⟩ := by
  classical
  dsimp only [linearUnitBallMap]
  split_ifs
  rfl

/-- `linearUnitBallMap d phi` is measurable with respect to the product Borel `σ`-algebra on
`linRewardClass (Metric.closedBall 0 1) phi` without any measurability assumptions on `𝒳`, `𝒜`,
or `phi`. -/
theorem measurable_linearUnitBallMap {𝒳 𝒜 : Type*} (d : ℕ)
    (phi : 𝒳 × 𝒜 → EuclideanSpace ℝ (Fin d)) :
    Measurable (linearUnitBallMap d phi) := by
  classical
  have hcomp : ∀ z : 𝒳 × 𝒜,
      Measurable (fun θ : EuclideanSpace ℝ (Fin d) ↦ (linearUnitBallMap d phi θ).1 z) := by
    intro z
    have hval : (fun θ : EuclideanSpace ℝ (Fin d) ↦ (linearUnitBallMap d phi θ).1 z) =
        fun θ ↦ if θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 then
          @inner ℝ (EuclideanSpace ℝ (Fin d)) _ θ (phi z) else 0 := by
      ext θ
      by_cases hθ : θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
      · rw [linearUnitBallMap_apply_of_mem d phi hθ, ite_eq_left_iff.mpr fun h ↦ absurd hθ h]
        exact linRewardFn_def phi θ z
      · rw [linearUnitBallMap_apply_of_notMem d phi hθ, ite_eq_right_iff.mpr fun h ↦ absurd h hθ]
        dsimp only
        rw [linRewardFn_def, inner_zero_left]
    rw [hval]
    exact Measurable.ite measurableSet_closedBall
      (continuous_id.inner continuous_const).measurable measurable_const
  exact Measurable.subtype_mk (measurable_pi_iff.mpr hcomp)

/-- Pushforward prior distribution on `linRewardClass (Metric.closedBall 0 1) phi` induced by
`unitBallUniformMeasure d` along `linearUnitBallMap d phi`. -/
noncomputable def linearUnitBallPrior {𝒳 𝒜 : Type*} (d : ℕ)
    (phi : 𝒳 × 𝒜 → EuclideanSpace ℝ (Fin d)) :
    Measure (linRewardClass (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) phi) :=
  (unitBallUniformMeasure d).map (linearUnitBallMap d phi)

/-- Unfolding lemma for `linearUnitBallPrior`. -/
theorem linearUnitBallPrior_def {𝒳 𝒜 : Type*} (d : ℕ)
    (phi : 𝒳 × 𝒜 → EuclideanSpace ℝ (Fin d)) :
    linearUnitBallPrior d phi = (unitBallUniformMeasure d).map (linearUnitBallMap d phi) := by
  rfl

/-- `linearUnitBallPrior d phi` is a probability measure. -/
theorem isProbabilityMeasure_linearUnitBallPrior {𝒳 𝒜 : Type*} (d : ℕ)
    (phi : 𝒳 × 𝒜 → EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (linearUnitBallPrior d phi) := by
  have hprob : IsProbabilityMeasure (unitBallUniformMeasure d) :=
    isProbabilityMeasure_unitBallUniformMeasure d
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_linearUnitBallMap d phi).aemeasurable).mpr hprob

/-- Every `supNormBall` in `ℱ : Set (𝒳 × 𝒜 → ℝ)` is measurable when `𝒳 × 𝒜` is countable. -/
theorem measurableSet_supNormBall_of_countable {𝒳 𝒜 : Type*} [Countable (𝒳 × 𝒜)]
    (ℱ : Set (𝒳 × 𝒜 → ℝ)) (f_star : ℱ) (δ : ℝ) :
    MeasurableSet (supNormBall f_star δ) := by
  have heq : supNormBall f_star δ =
      ⋂ z : 𝒳 × 𝒜, (fun f : ℱ ↦ f.1 z) ⁻¹' Set.Icc (f_star.1 z - δ) (f_star.1 z + δ) := by
    ext f
    simp only [mem_supNormBall_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_Icc, abs_sub_le_iff]
    exact forall_congr' fun z ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [heq]
  exact MeasurableSet.iInter fun z ↦
    measurableSet_Icc.preimage ((measurable_pi_apply z).comp measurable_subtype_coe)

/-- Volumetric prior mass lower bound on `supNormBall` for `linearUnitBallPrior`: for any
`θ_star ∈ Metric.closedBall 0 1`, `‖phi z‖ ≤ 1`, and `0 < δ ≤ 2`, the `supNormBall` around
`linRewardFn phi θ_star` has mass at least `(δ / 2) ^ d`. -/
theorem linearUnitBallPrior_supNormBall_ge {𝒳 𝒜 : Type*} {d : ℕ}
    {phi : 𝒳 × 𝒜 → EuclideanSpace ℝ (Fin d)} (hphi : ∀ z : 𝒳 × 𝒜, ‖phi z‖ ≤ 1)
    {θ_star : EuclideanSpace ℝ (Fin d)}
    (hθ_star : θ_star ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 2) :
    (δ / 2) ^ d ≤
      (linearUnitBallPrior d phi
        (supNormBall (ℱ := linRewardClass (Metric.closedBall 0 1) phi)
          ⟨linRewardFn phi θ_star, mem_linRewardClass_iff.mpr ⟨θ_star, hθ_star, rfl⟩⟩
          δ)).toReal := by
  let f_star : linRewardClass (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) phi :=
    ⟨linRewardFn phi θ_star, mem_linRewardClass_iff.mpr ⟨θ_star, hθ_star, rfl⟩⟩
  let c : EuclideanSpace ℝ (Fin d) := (1 - δ / 2) • θ_star
  let B_sub : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall c (δ / 2)
  have hθ_norm : ‖θ_star‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hθ_star
  have h1_nonneg : 0 ≤ 1 - δ / 2 := by linarith
  have hB_sub_unit : B_sub ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    intro θ hθ
    have hdist : ‖θ - c‖ ≤ δ / 2 := by simpa [B_sub, Metric.mem_closedBall, dist_eq_norm] using hθ
    have hc_norm : ‖c‖ ≤ 1 - δ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg h1_nonneg]
      exact mul_le_of_le_one_right h1_nonneg hθ_norm
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖θ‖ = ‖(θ - c) + c‖ := by simp
      _ ≤ ‖θ - c‖ + ‖c‖ := norm_add_le _ _
      _ ≤ δ / 2 + (1 - δ / 2) := add_le_add hdist hc_norm
      _ = 1 := by ring
  have hB_sub_pre : B_sub ⊆ linearUnitBallMap d phi ⁻¹' supNormBall f_star δ := by
    intro θ hθ
    have hθ_unit : θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := hB_sub_unit hθ
    have hdist : ‖θ - c‖ ≤ δ / 2 := by simpa [B_sub, Metric.mem_closedBall, dist_eq_norm] using hθ
    have hdiff : θ - θ_star = (θ - c) - (δ / 2) • θ_star := by
      dsimp only [c]
      rw [sub_smul, one_smul]
      abel
    have hnorm_sub : ‖θ - θ_star‖ ≤ δ := by
      have hsmul : ‖(δ / 2) • θ_star‖ ≤ δ / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) hθ_norm
      calc ‖θ - θ_star‖ = ‖(θ - c) - (δ / 2) • θ_star‖ := by rw [hdiff]
        _ ≤ ‖θ - c‖ + ‖(δ / 2) • θ_star‖ := norm_sub_le _ _
        _ ≤ δ / 2 + δ / 2 := add_le_add hdist hsmul
        _ = δ := add_halves δ
    change linearUnitBallMap d phi θ ∈ supNormBall f_star δ
    rw [linearUnitBallMap_apply_of_mem d phi hθ_unit]
    exact linRewardFn_mem_supNormBall_of_norm_sub_le hphi hθ_unit hθ_star hnorm_sub
  have hvol_unit : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) =
      ENNReal.ofReal (EuclideanSpace.unitBallVolume d * (1 : ℝ) ^ d) :=
    EuclideanSpace.volume_closedBall_eq_ofReal d zero_le_one
  have hvol_pos : 0 < volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [hvol_unit, ENNReal.ofReal_pos]
    exact mul_pos (EuclideanSpace.unitBallVolume_pos d) (by norm_num)
  have hvol_top : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ := by
    rw [hvol_unit]
    exact ENNReal.ofReal_ne_top
  have hmeas_sub : unitBallUniformMeasure d B_sub = ENNReal.ofReal ((δ / 2) ^ d) := by
    rw [unitBallUniformMeasure_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply' measurableSet_closedBall, Set.inter_eq_left.mpr hB_sub_unit]
    have hB_vol : volume B_sub =
        ENNReal.ofReal ((δ / 2) ^ d) *
          volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      simpa only [finrank_euclideanSpace_fin] using
        (volume : Measure (EuclideanSpace ℝ (Fin d))).addHaar_closedBall' c (by positivity)
    rw [hB_vol, ← mul_assoc, mul_comm _ (ENNReal.ofReal ((δ / 2) ^ d)), mul_assoc,
      ENNReal.inv_mul_cancel hvol_pos.ne' hvol_top, mul_one]
  have hprob_prior : IsProbabilityMeasure (linearUnitBallPrior d phi) :=
    isProbabilityMeasure_linearUnitBallPrior d phi
  have hle_meas : unitBallUniformMeasure d B_sub ≤
      linearUnitBallPrior d phi (supNormBall f_star δ) :=
    (measure_mono hB_sub_pre).trans
      (Measure.le_map_apply (measurable_linearUnitBallMap d phi).aemeasurable _)
  have hle_real := ENNReal.toReal_mono (measure_ne_top _ _) hle_meas
  rwa [hmeas_sub, ENNReal.toReal_ofReal (pow_nonneg (by positivity) d)] at hle_real

/-- Negative log-prior-mass upper bound for `linearUnitBallPrior`: for `‖phi z‖ ≤ 1`,
`θ_star ∈ Metric.closedBall 0 1`, and `0 < δ ≤ 2`,
`log (1 / linearUnitBallPrior d phi (supNormBall f_star δ)) ≤ d * log (2 / δ)`. -/
theorem neg_log_linearUnitBallPrior_supNormBall_le {𝒳 𝒜 : Type*} {d : ℕ}
    {phi : 𝒳 × 𝒜 → EuclideanSpace ℝ (Fin d)} (hphi : ∀ z : 𝒳 × 𝒜, ‖phi z‖ ≤ 1)
    {θ_star : EuclideanSpace ℝ (Fin d)}
    (hθ_star : θ_star ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 2) :
    Real.log (1 / (linearUnitBallPrior d phi
        (supNormBall (ℱ := linRewardClass (Metric.closedBall 0 1) phi)
          ⟨linRewardFn phi θ_star, mem_linRewardClass_iff.mpr ⟨θ_star, hθ_star, rfl⟩⟩
          δ)).toReal) ≤ (d : ℝ) * Real.log (2 / δ) := by
  have hge := linearUnitBallPrior_supNormBall_ge hphi hθ_star hδ_pos hδ_le
  have hpow_pos : 0 < (δ / 2) ^ d := pow_pos (half_pos hδ_pos) d
  have hinv_le : 1 / (linearUnitBallPrior d phi
      (supNormBall (ℱ := linRewardClass (Metric.closedBall 0 1) phi)
        ⟨linRewardFn phi θ_star, mem_linRewardClass_iff.mpr ⟨θ_star, hθ_star, rfl⟩⟩
        δ)).toReal ≤ (2 / δ) ^ d := by
    refine (one_div_le_one_div_of_le hpow_pos hge).trans_eq ?_
    rw [one_div, ← inv_pow, inv_div]
  have hlog := Real.log_le_log (one_div_pos.mpr (lt_of_lt_of_le hpow_pos hge)) hinv_le
  rwa [Real.log_pow] at hlog

end UnitBallPrior

/-! ### Log-Partition Horizon Bound for the Linear Unit-Ball Prior -/

section LinearLogPartition

variable {𝒳 𝒜 Ω : Type*}

private lemma integrable_and_integral_finset_sum {ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset ι) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, g i ω) P ∧
      ∫ ω, (∑ i ∈ s, g i ω) ∂P = ∑ i ∈ s, ∫ ω, g i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨hint_s, heq_s⟩ := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hint_a : Integrable (g a) P := hg a (Finset.mem_insert_self a s)
    have hfn : (fun ω ↦ ∑ i ∈ insert a s, g i ω) = fun ω ↦ g a ω + ∑ i ∈ s, g i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [hfn, Finset.sum_insert ha]
    exact ⟨hint_a.add hint_s, (integral_add hint_a hint_s).trans (by rw [heq_s])⟩

private lemma maxActReward_mem_Icc_of_abs_le_one {actSet : Set 𝒜} (hne : actSet.Nonempty)
    {f : 𝒳 × 𝒜 → ℝ} (hf : ∀ z, |f z| ≤ 1) (x : 𝒳) :
    maxActReward actSet f x ∈ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨a₀, ha₀⟩ := hne
  have hbdd : BddAbove ((fun act ↦ f (x, act)) '' actSet) :=
    ⟨1, by rintro _ ⟨b, _, rfl⟩; exact (abs_le.mp (hf (x, b))).2⟩
  refine ⟨?_, ?_⟩
  · exact (abs_le.mp (hf (x, a₀))).1.trans
      (by rw [maxActReward_def]; exact le_csSup hbdd ⟨a₀, ha₀, rfl⟩)
  · rw [maxActReward_def]
    refine csSup_le ⟨f (x, a₀), a₀, ha₀, rfl⟩ ?_
    rintro _ ⟨b, _, rfl⟩
    exact (abs_le.mp (hf (x, b))).2

private lemma abs_maxActReward_sub_le_of_abs_le_one {actSet : Set 𝒜} (hne : actSet.Nonempty)
    {f₁ f₂ : 𝒳 × 𝒜 → ℝ} (hf₁ : ∀ z, |f₁ z| ≤ 1) (hf₂ : ∀ z, |f₂ z| ≤ 1) {x : 𝒳} {δ : ℝ}
    (hclose : ∀ act ∈ actSet, |f₁ (x, act) - f₂ (x, act)| ≤ δ) :
    |maxActReward actSet f₁ x - maxActReward actSet f₂ x| ≤ δ := by
  obtain ⟨a₀, ha₀⟩ := hne
  have hle : ∀ (g₁ g₂ : 𝒳 × 𝒜 → ℝ), (∀ z, |g₂ z| ≤ 1) →
      (∀ act ∈ actSet, g₁ (x, act) ≤ g₂ (x, act) + δ) →
      maxActReward actSet g₁ x ≤ maxActReward actSet g₂ x + δ := by
    intro g₁ g₂ hg₂ hpt
    have hbdd : BddAbove ((fun act ↦ g₂ (x, act)) '' actSet) :=
      ⟨1, by rintro _ ⟨b, _, rfl⟩; exact (abs_le.mp (hg₂ (x, b))).2⟩
    rw [maxActReward_def]
    refine csSup_le ⟨g₁ (x, a₀), a₀, ha₀, rfl⟩ ?_
    rintro _ ⟨b, hb, rfl⟩
    have hle_b : g₂ (x, b) ≤ maxActReward actSet g₂ x := by
      rw [maxActReward_def]
      exact le_csSup hbdd ⟨b, hb, rfl⟩
    linarith [hpt b hb, hle_b]
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add, add_comm δ]
    exact hle f₁ f₂ hf₂ fun b hb ↦ by linarith [(abs_sub_le_iff.mp (hclose b hb)).1]
  · rw [sub_le_iff_le_add, add_comm δ]
    exact hle f₂ f₁ hf₁ fun b hb ↦ by linarith [(abs_sub_le_iff.mp (hclose b hb)).2]

private lemma abs_fgtsVaCenteredPotential_le_of_abs_le_one {ℱ : Set (𝒳 × 𝒜 → ℝ)}
    (hℱ : ∀ f ∈ ℱ, ∀ z : 𝒳 × 𝒜, |f z| ≤ 1) (f_star : ℱ)
    (alpha c : ℝ) (sigma : ℕ → ℝ) {T : ℕ} (actSet : Fin T → 𝒳 → Set 𝒜)
    (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜) (r : Fin T → Ω → ℝ)
    (t : Fin T) (ω : Ω) (hact_ne : (actSet t (x t ω)).Nonempty) (f : ℱ) :
    |fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω f| ≤
      (∑ s : Fin t.1, |invVarWeight alpha sigma s.1| *
        (1 + 4 * |r ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω|)) +
      2 * |feelGoodCoeff c alpha sigma t.1| := by
  rw [fgtsVaCenteredPotential_def]
  have h1 : |∑ s : Fin t.1, invVarWeight alpha sigma s.1 *
      sqLossDiff f.1 f_star.1
        (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)
        (a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)
        (r ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)| ≤
      ∑ s : Fin t.1, |invVarWeight alpha sigma s.1| *
        (1 + 4 * |r ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    set z := (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω, a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)
    set r₀ := r ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω
    rw [sqLossDiff_def]
    have hrew : (r₀ - f.1 z) ^ 2 - (r₀ - f_star.1 z) ^ 2 =
        (f.1 z ^ 2 - f_star.1 z ^ 2) - 2 * r₀ * (f.1 z - f_star.1 z) := by ring
    have hf_sq : f.1 z ^ 2 ≤ 1 := by nlinarith [abs_le.mp (hℱ f.1 f.2 z)]
    have hs_sq : f_star.1 z ^ 2 ≤ 1 := by nlinarith [abs_le.mp (hℱ f_star.1 f_star.2 z)]
    have hsq_diff : |f.1 z ^ 2 - f_star.1 z ^ 2| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (f.1 z), sq_nonneg (f_star.1 z)]
    have hfd_le : |f.1 z - f_star.1 z| ≤ 2 := by
      rw [abs_le]
      obtain ⟨hf0, hf1⟩ := abs_le.mp (hℱ f.1 f.2 z)
      obtain ⟨hs0, hs1⟩ := abs_le.mp (hℱ f_star.1 f_star.2 z)
      constructor <;> linarith
    have hmul_r : |2 * r₀ * (f.1 z - f_star.1 z)| ≤ 4 * |r₀| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith [abs_nonneg r₀]
    rw [hrew]
    linarith [abs_sub (f.1 z ^ 2 - f_star.1 z ^ 2) (2 * r₀ * (f.1 z - f_star.1 z))]
  have h2 : |feelGoodCoeff c alpha sigma t.1 *
      feelGoodTerm (actSet t (x t ω)) f.1 f_star.1 (x t ω)| ≤
      2 * |feelGoodCoeff c alpha sigma t.1| := by
    rw [abs_mul, feelGoodTerm_def]
    obtain ⟨h10, h11⟩ := maxActReward_mem_Icc_of_abs_le_one hact_ne (hℱ f.1 f.2) (x t ω)
    obtain ⟨h20, h21⟩ := maxActReward_mem_Icc_of_abs_le_one hact_ne (hℱ f_star.1 f_star.2) (x t ω)
    have hfg : |maxActReward (actSet t (x t ω)) f.1 (x t ω) -
        maxActReward (actSet t (x t ω)) f_star.1 (x t ω)| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith
    nlinarith [abs_nonneg (feelGoodCoeff c alpha sigma t.1)]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

private lemma neg_fgtsVaCenteredPotential_ge_of_mem_supNormBall_of_abs_le_one
    {ℱ : Set (𝒳 × 𝒜 → ℝ)} (hℱ : ∀ f ∈ ℱ, ∀ z : 𝒳 × 𝒜, |f z| ≤ 1) (f_star : ℱ)
    {alpha c : ℝ} (hc : 0 ≤ c) (sigma : ℕ → ℝ) {T : ℕ}
    (actSet : Fin T → 𝒳 → Set 𝒜) (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜) (r eps : Fin T → Ω → ℝ)
    (t : Fin T) (ω : Ω) (hact_ne : (actSet t (x t ω)).Nonempty)
    (hr : ∀ s : Fin T, r s ω = f_star.1 (x s ω, a s ω) + eps s ω)
    {δ : ℝ} {f : ℱ} (hf : f ∈ supNormBall f_star δ) :
    -(∑ s : Fin t.1, invVarWeight alpha sigma s.1 *
        (2 * |eps ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω| * δ + δ ^ 2)) -
      feelGoodCoeff c alpha sigma t.1 * δ ≤
      -fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω f := by
  rw [fgtsVaCenteredPotential_def]
  have hsum : ∑ s : Fin t.1, invVarWeight alpha sigma s.1 *
      sqLossDiff f.1 f_star.1
        (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)
        (a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)
        (r ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω) ≤
      ∑ s : Fin t.1, invVarWeight alpha sigma s.1 *
        (2 * |eps ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω| * δ + δ ^ 2) := by
    refine Finset.sum_le_sum fun s _ ↦ ?_
    set s' : Fin T := ⟨s.1, Nat.lt_trans s.2 t.2⟩
    have hinv_nonneg : 0 ≤ invVarWeight alpha sigma s.1 := by
      change 0 ≤ ((regStd alpha sigma s.1) ^ 2)⁻¹
      positivity
    apply mul_le_mul_of_nonneg_left _ hinv_nonneg
    rw [hr s', sqLossDiff_add_noise, leastSqErr_def]
    have hd : |f.1 (x s' ω, a s' ω) - f_star.1 (x s' ω, a s' ω)| ≤ δ :=
      mem_supNormBall_iff.mp hf (x s' ω, a s' ω)
    have hsq : (f.1 (x s' ω, a s' ω) - f_star.1 (x s' ω, a s' ω)) ^ 2 ≤ δ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hd 2
    have habs : |-2 * eps s' ω * (f.1 (x s' ω, a s' ω) - f_star.1 (x s' ω, a s' ω))| ≤
        2 * |eps s' ω| * δ := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left hd (by positivity)
    linarith [le_abs_self (-2 * eps s' ω * (f.1 (x s' ω, a s' ω) - f_star.1 (x s' ω, a s' ω)))]
  have hfg_abs : |maxActReward (actSet t (x t ω)) f.1 (x t ω) -
      maxActReward (actSet t (x t ω)) f_star.1 (x t ω)| ≤ δ :=
    abs_maxActReward_sub_le_of_abs_le_one hact_ne (hℱ f.1 f.2) (hℱ f_star.1 f_star.2)
      fun act _ ↦ mem_supNormBall_iff.mp hf (x t ω, act)
  have hfg : -δ ≤ feelGoodTerm (actSet t (x t ω)) f.1 f_star.1 (x t ω) := by
    rw [feelGoodTerm_def]
    linarith [(abs_le.mp hfg_abs).1]
  have hcoeff_nonneg : 0 ≤ feelGoodCoeff c alpha sigma t.1 := by
    change 0 ≤ c * Real.sqrt (cumRegVar alpha sigma (t.1 + 1)) / (regStd alpha sigma t.1) ^ 2
    positivity
  linarith [mul_le_mul_of_nonneg_left hfg hcoeff_nonneg]

private lemma logPartitionStep_le_of_supNormBall_abs_le_one [mΩ : MeasurableSpace Ω]
    {ℱ : Set (𝒳 × 𝒜 → ℝ)} [MeasurableSpace ℱ]
    {P : Measure Ω} [IsProbabilityMeasure P] {p₀ : Measure ℱ} [IsProbabilityMeasure p₀]
    (hℱ : ∀ f ∈ ℱ, ∀ z : 𝒳 × 𝒜, |f z| ≤ 1) (f_star : ℱ)
    {alpha c sigmaMax : ℝ} (halpha_pos : 0 < alpha) (halpha_le : alpha ≤ 1)
    (hc : 0 ≤ c) (hsigmaMax : 0 < sigmaMax) {sigma : ℕ → ℝ} {T : ℕ}
    (hsigma_nonneg : ∀ s : Fin T, 0 ≤ sigma s.1) (hsigma_le : ∀ s : Fin T, sigma s.1 ≤ sigmaMax)
    (hball_meas : MeasurableSet (supNormBall f_star (logPartitionRadius alpha sigmaMax T)))
    {mu_lower : ℝ} (hmu_pos : 0 < mu_lower)
    (hmu_le : mu_lower ≤ (p₀ (supNormBall f_star (logPartitionRadius alpha sigmaMax T))).toReal)
    (actSet : Fin T → 𝒳 → Set 𝒜) (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜)
    (r eps : Fin T → Ω → ℝ) (hr : ∀ s : Fin T, ∀ ω, r s ω = f_star.1 (x s ω, a s ω) + eps s ω)
    (G : Fin T → MeasurableSpace Ω) (hG_le : ∀ s : Fin T, G s ≤ mΩ)
    (heps_meas : ∀ s : Fin T, AEStronglyMeasurable (eps s) P)
    (hsub : ∀ s : Fin T, IsCondSubgaussianNoise (G s) (eps s) (sigma s.1 ^ 2) P)
    (t : Fin T) (hact_ne : ∀ ω, (actSet t (x t ω)).Nonempty)
    (hmeas_cent : ∀ ω,
      AEMeasurable (fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω) p₀) :
    logPartitionStep P p₀ f_star alpha c sigma actSet x a r t ≤
      Real.log (1 / mu_lower) + alpha / 2 + c / Real.sqrt T := by
  set δ := logPartitionRadius alpha sigmaMax T
  set B := supNormBall f_star δ
  have hball_pos : 0 < (p₀ B).toReal := lt_of_lt_of_le hmu_pos hmu_le
  have hT : 1 ≤ T := Nat.one_le_of_lt t.2
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hδ_pos : 0 < δ := logPartitionRadius_pos hT halpha_pos hsigmaMax
  have hlog_mono : Real.log (1 / (p₀ B).toReal) ≤ Real.log (1 / mu_lower) :=
    Real.log_le_log (one_div_pos.mpr hball_pos) (one_div_le_one_div_of_le hmu_pos hmu_le)
  rw [logPartitionStep_def, ← integral_neg]
  by_cases hint : Integrable (fun ω : Ω ↦ -Real.log (∫ f : ℱ,
      Real.exp (-fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω f) ∂p₀)) P
  · set C₀ := Real.log (1 / (p₀ B).toReal) + feelGoodCoeff c alpha sigma t.1 * δ
    let g : Fin t.1 → Ω → ℝ := fun s ω ↦ invVarWeight alpha sigma s.1 *
      (2 * |eps ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω| * δ + δ ^ 2)
    let R : Ω → ℝ := fun ω ↦ C₀ + ∑ s : Fin t.1, g s ω
    have hpoint : ∀ ω : Ω, -Real.log (∫ f : ℱ,
        Real.exp (-fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω f) ∂p₀) ≤ R ω := by
      intro ω
      set L := -(∑ s : Fin t.1, g s ω) - feelGoodCoeff c alpha sigma t.1 * δ
      have hexp_int : Integrable (fun f : ℱ ↦
          Real.exp (-fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω f)) p₀ := by
        simpa only [neg_one_mul] using InformationTheory.integrable_exp_mul_of_ae_abs_le
          (hmeas_cent ω) (ae_of_all p₀ fun f ↦
            abs_fgtsVaCenteredPotential_le_of_abs_le_one hℱ f_star alpha c sigma actSet
              x a r t ω (hact_ne ω) f) (-1)
      have hconst_le := setIntegral_mono_on (integrable_const (Real.exp L)) hexp_int.integrableOn
        hball_meas fun f hf ↦ Real.exp_le_exp.mpr <|
          neg_fgtsVaCenteredPotential_ge_of_mem_supNormBall_of_abs_le_one hℱ f_star hc sigma actSet
            x a r eps t ω (hact_ne ω) (fun s ↦ hr s ω) hf
      rw [setIntegral_const, smul_eq_mul, measureReal_def] at hconst_le
      have hprod_le := hconst_le.trans
        (setIntegral_le_integral hexp_int (ae_of_all p₀ fun _ ↦ (Real.exp_pos _).le))
      have hlog_le := Real.log_le_log (mul_pos hball_pos (Real.exp_pos L)) hprod_le
      rw [Real.log_mul hball_pos.ne' (Real.exp_pos L).ne', Real.log_exp] at hlog_le
      have hR_eq : R ω = -Real.log ((p₀ B).toReal) - L := by
        dsimp only [R, C₀, L]; rw [one_div, Real.log_inv]; ring
      linarith
    have habs_int : ∀ s : Fin T, Integrable (fun ω ↦ |eps s ω|) P := fun s ↦ by
      obtain ⟨hint_sq, _⟩ := integral_sq_le_of_isCondSubgaussianNoise (G s) (hG_le s)
        (heps_meas s) (hsub s)
      refine (hint_sq.add (integrable_const 1)).mono'
        (by simpa only [Real.norm_eq_abs] using (heps_meas s).norm) (ae_of_all P fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (abs_nonneg _), Pi.add_apply]
      nlinarith [sq_nonneg (|eps s ω| - 1), sq_abs (eps s ω)]
    obtain ⟨hsum_int, heq_sum⟩ := integrable_and_integral_finset_sum (P := P) Finset.univ
      (g := g) fun s _ ↦ (((habs_int ⟨s.1, Nat.lt_trans s.2 t.2⟩).const_mul 2).mul_const δ
        |>.add (integrable_const (δ ^ 2))).const_mul _
    have hint_le : ∫ ω, -Real.log (∫ f : ℱ,
        Real.exp (-fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω f) ∂p₀) ∂P ≤
        ∫ ω, R ω ∂P := integral_mono hint ((integrable_const C₀).add hsum_int) hpoint
    have hint_R_eq : ∫ ω, R ω ∂P = C₀ + ∑ s : Fin t.1, invVarWeight alpha sigma s.1 *
        (2 * (∫ ω, |eps ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω| ∂P) * δ + δ ^ 2) := by
      dsimp only [R]
      rw [integral_add (integrable_const C₀) hsum_int, heq_sum]
      simp only [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
        one_mul]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      set s' : Fin T := ⟨s.1, Nat.lt_trans s.2 t.2⟩
      dsimp only [g]
      rw [integral_const_mul, integral_add (((habs_int s').const_mul 2).mul_const δ)
        (integrable_const (δ ^ 2)), integral_mul_const, integral_const_mul]
      simp [measureReal_def]
    have hδ_le1 : δ ≤ alpha ^ 2 / (2 * (T : ℝ)) := by
      dsimp only [δ]; rw [logPartitionRadius_def]
      exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)
    have hδ_mul_sigma : sigmaMax * δ ≤ alpha ^ 2 / (2 * (T : ℝ)) := by
      dsimp only [δ]; rw [logPartitionRadius_def]
      have hmin_mul : sigmaMax * min 1 sigmaMax⁻¹ ≤ 1 :=
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hsigmaMax.le).trans_eq
          (mul_inv_cancel₀ hsigmaMax.ne')
      calc sigmaMax * (alpha ^ 2 / (2 * (T : ℝ)) * min 1 sigmaMax⁻¹)
          = (alpha ^ 2 / (2 * (T : ℝ))) * (sigmaMax * min 1 sigmaMax⁻¹) := by ring
        _ ≤ (alpha ^ 2 / (2 * (T : ℝ))) * 1 := mul_le_mul_of_nonneg_left hmin_mul (by positivity)
        _ = alpha ^ 2 / (2 * (T : ℝ)) := mul_one _
    have hsum_bound : ∑ s : Fin t.1, invVarWeight alpha sigma s.1 *
        (2 * (∫ ω, |eps ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω| ∂P) * δ + δ ^ 2) ≤ alpha / 2 := by
      have hterm : ∀ s : Fin t.1, invVarWeight alpha sigma s.1 *
          (2 * (∫ ω, |eps ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω| ∂P) * δ + δ ^ 2) ≤
          alpha / (2 * (T : ℝ)) + alpha / (4 * (T : ℝ) ^ 2) := by
        intro s
        set s' : Fin T := ⟨s.1, Nat.lt_trans s.2 t.2⟩
        set sb := regStd alpha sigma s.1
        have hsb_ge : alpha ≤ sb := le_regStd alpha sigma s.1
        have hsb_pos : 0 < sb := lt_of_lt_of_le halpha_pos hsb_ge
        have habs_le : ∫ ω, |eps s' ω| ∂P ≤ sb / 2 :=
          (integral_abs_le_of_isCondSubgaussianNoise (G s') (hG_le s') (heps_meas s')
            (hsigma_nonneg s') (hsub s')).trans
            (div_le_div_of_nonneg_right (sigma_le_regStd alpha sigma s.1) (by norm_num))
        change (sb ^ 2)⁻¹ * (2 * (∫ ω, |eps s' ω| ∂P) * δ + δ ^ 2) ≤ _
        have h1 : (sb ^ 2)⁻¹ * (2 * (∫ ω, |eps s' ω| ∂P) * δ + δ ^ 2) ≤
            (sb ^ 2)⁻¹ * (2 * (sb / 2) * δ + δ ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith [hδ_pos.le]) (by positivity)
        have hstep1 : (sb ^ 2)⁻¹ * (2 * (∫ ω, |eps s' ω| ∂P) * δ + δ ^ 2) ≤
            δ / sb + (δ / sb) ^ 2 := h1.trans_eq (by field_simp [hsb_pos.ne'])
        have hratio : δ / sb ≤ alpha / (2 * (T : ℝ)) := by
          refine (div_le_div_of_nonneg_left hδ_pos.le halpha_pos hsb_ge).trans ?_
          rw [div_le_iff₀ halpha_pos]
          exact hδ_le1.trans_eq (by ring)
        have hsq1 : (δ / sb) ^ 2 ≤ alpha ^ 2 / (4 * (T : ℝ) ^ 2) :=
          (pow_le_pow_left₀ (by positivity) hratio 2).trans_eq (by ring)
        have hsq_ratio : (δ / sb) ^ 2 ≤ alpha / (4 * (T : ℝ) ^ 2) :=
          hsq1.trans (div_le_div_of_nonneg_right (by nlinarith) (by positivity))
        linarith
      have ht_le : (t.1 : ℝ) ≤ (T : ℝ) - 1 := by
        have hcast : (t.1 : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast t.2
        linarith
      have hid : ((T : ℝ) - 1) * (alpha / (2 * (T : ℝ)) + alpha / (4 * (T : ℝ) ^ 2)) =
          alpha / 2 - alpha * ((T : ℝ) + 1) / (4 * (T : ℝ) ^ 2) := by
        field_simp [hT_pos.ne']; ring
      have hrem : 0 ≤ alpha * ((T : ℝ) + 1) / (4 * (T : ℝ) ^ 2) := by positivity
      calc ∑ s : Fin t.1, invVarWeight alpha sigma s.1 *
              (2 * (∫ ω, |eps ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω| ∂P) * δ + δ ^ 2)
          ≤ ∑ _s : Fin t.1, (alpha / (2 * (T : ℝ)) + alpha / (4 * (T : ℝ) ^ 2)) :=
            Finset.sum_le_sum fun s _ ↦ hterm s
        _ = (t.1 : ℝ) * (alpha / (2 * (T : ℝ)) + alpha / (4 * (T : ℝ) ^ 2)) := by simp; ring
        _ ≤ ((T : ℝ) - 1) * (alpha / (2 * (T : ℝ)) + alpha / (4 * (T : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right ht_le (by positivity)
        _ ≤ alpha / 2 := by linarith
    have hfg_bound : feelGoodCoeff c alpha sigma t.1 * δ ≤ c / Real.sqrt T := by
      have hcum_le : cumRegVar alpha sigma (t.1 + 1) ≤ (T : ℝ) * (max sigmaMax 1) ^ 2 := by
        have hmono := cumRegVar_mono alpha sigma (Nat.succ_le_of_lt t.2)
        refine hmono.trans ?_
        have hterm_le : ∀ s ∈ Finset.range T,
            (regStd alpha sigma s) ^ 2 ≤ (max sigmaMax 1) ^ 2 := by
          intro s hs
          have hs_lt : s < T := Finset.mem_range.mp hs
          have hreg : regStd alpha sigma s ≤ max sigmaMax 1 := max_le
            ((hsigma_le ⟨s, hs_lt⟩).trans (le_max_left _ _)) (halpha_le.trans (le_max_right _ _))
          exact pow_le_pow_left₀ (regStd_pos halpha_pos sigma s).le hreg 2
        calc cumRegVar alpha sigma T
            ≤ ∑ _s ∈ Finset.range T, (max sigmaMax 1) ^ 2 := Finset.sum_le_sum hterm_le
          _ = (T : ℝ) * (max sigmaMax 1) ^ 2 := by simp
      have hsqrt_le : Real.sqrt (cumRegVar alpha sigma (t.1 + 1)) ≤
          Real.sqrt T * max sigmaMax 1 := by
        refine (Real.sqrt_le_sqrt hcum_le).trans_eq ?_
        rw [Real.sqrt_mul (Nat.cast_nonneg T), Real.sqrt_sq (zero_le_one.trans (le_max_right _ _))]
      have hmax_δ : max sigmaMax 1 * δ ≤ alpha ^ 2 / (2 * (T : ℝ)) := by
        rw [max_mul_of_nonneg _ _ hδ_pos.le]
        exact max_le hδ_mul_sigma (by simpa only [one_mul] using hδ_le1)
      have hsb_sq : alpha ^ 2 ≤ (regStd alpha sigma t.1) ^ 2 :=
        pow_le_pow_left₀ halpha_pos.le (le_regStd alpha sigma t.1) 2
      change (c * Real.sqrt (cumRegVar alpha sigma (t.1 + 1)) / (regStd alpha sigma t.1) ^ 2) *
        δ ≤ c / Real.sqrt T
      calc (c * Real.sqrt (cumRegVar alpha sigma (t.1 + 1)) / (regStd alpha sigma t.1) ^ 2) * δ
          = (c * Real.sqrt (cumRegVar alpha sigma (t.1 + 1)) * δ) /
              (regStd alpha sigma t.1) ^ 2 := by ring
        _ ≤ (c * Real.sqrt (cumRegVar alpha sigma (t.1 + 1)) * δ) / alpha ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos halpha_pos) hsb_sq
        _ ≤ (c * (Real.sqrt T * max sigmaMax 1) * δ) / alpha ^ 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le hc) hδ_pos.le)
              (by positivity)
        _ = (c * Real.sqrt T * (max sigmaMax 1 * δ)) / alpha ^ 2 := by ring
        _ ≤ (c * Real.sqrt T * (alpha ^ 2 / (2 * (T : ℝ)))) / alpha ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmax_δ (by positivity))
              (by positivity)
        _ = c / (2 * Real.sqrt T) := by
            rw [div_eq_div_iff (pow_ne_zero 2 halpha_pos.ne')
              (mul_ne_zero two_ne_zero hsqrtT_pos.ne')]
            have hsq : Real.sqrt T * Real.sqrt T = (T : ℝ) := Real.mul_self_sqrt hT_pos.le
            field_simp [hT_pos.ne']; nlinarith
        _ ≤ c / Real.sqrt T := div_le_div_of_nonneg_left hc hsqrtT_pos (by linarith)
    dsimp only [C₀] at hint_R_eq
    linarith
  · rw [integral_undef hint]
    have hball_le_one : (p₀ B).toReal ≤ 1 := by
      have hle : p₀ B ≤ p₀ Set.univ := measure_mono (Set.subset_univ B)
      rw [measure_univ] at hle
      exact (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans_eq ENNReal.toReal_one
    have hlog_nonneg : 0 ≤ Real.log (1 / (p₀ B).toReal) := by
      rw [one_div, Real.log_inv]
      exact neg_nonneg.mpr (Real.log_nonpos hball_pos.le hball_le_one)
    linarith [div_nonneg hc (Real.sqrt_nonneg T)]

/-- Horizon log-partition envelope bound for `linearUnitBallPrior`: under unit-norm features
`∀ z, ‖phi z‖ ≤ 1`, `θ_star ∈ Metric.closedBall 0 1`, `0 < alpha ≤ 1`, `0 ≤ c`, `0 < sigmaMax`,
and `1 ≤ T`,
$Z \le \max\{1, d \log(2 / \delta) + \alpha / 2 + c / \sqrt{T}\}$
where $\delta = \frac{\alpha^2}{2T} \min\{1, \sigma^{-1}\}$. -/
theorem logPartitionMax_le_linearUnitBallPrior [mΩ : MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {phi : 𝒳 × 𝒜 → EuclideanSpace ℝ (Fin d)} (hphi : ∀ z : 𝒳 × 𝒜, ‖phi z‖ ≤ 1)
    {θ_star : EuclideanSpace ℝ (Fin d)}
    (hθ_star : θ_star ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
    {alpha c sigmaMax : ℝ} (halpha_pos : 0 < alpha) (halpha_le : alpha ≤ 1)
    (hc : 0 ≤ c) (hsigmaMax : 0 < sigmaMax) {sigma : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hsigma_nonneg : ∀ s : Fin T, 0 ≤ sigma s.1) (hsigma_le : ∀ s : Fin T, sigma s.1 ≤ sigmaMax)
    (hball_meas : MeasurableSet
      (supNormBall (ℱ := linRewardClass (Metric.closedBall 0 1) phi)
        ⟨linRewardFn phi θ_star, mem_linRewardClass_iff.mpr ⟨θ_star, hθ_star, rfl⟩⟩
        (logPartitionRadius alpha sigmaMax T)))
    (actSet : Fin T → 𝒳 → Set 𝒜) (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜)
    (r eps : Fin T → Ω → ℝ)
    (hr : ∀ s : Fin T, ∀ ω, r s ω = linRewardFn phi θ_star (x s ω, a s ω) + eps s ω)
    (G : Fin T → MeasurableSpace Ω) (hG_le : ∀ s : Fin T, G s ≤ mΩ)
    (heps_meas : ∀ s : Fin T, AEStronglyMeasurable (eps s) P)
    (hsub : ∀ s : Fin T, IsCondSubgaussianNoise (G s) (eps s) (sigma s.1 ^ 2) P)
    (hact_ne : ∀ t ω, (actSet t (x t ω)).Nonempty)
    (hmeas_cent : ∀ t ω,
      AEMeasurable (fgtsVaCenteredPotential
        (ℱ := linRewardClass (Metric.closedBall 0 1) phi)
        ⟨linRewardFn phi θ_star, mem_linRewardClass_iff.mpr ⟨θ_star, hθ_star, rfl⟩⟩
        alpha c sigma actSet x a r t ω) (linearUnitBallPrior d phi)) :
    logPartitionMax P (linearUnitBallPrior d phi)
        ⟨linRewardFn phi θ_star, mem_linRewardClass_iff.mpr ⟨θ_star, hθ_star, rfl⟩⟩
        alpha c sigma actSet x a r ≤
      max 1 ((d : ℝ) * Real.log (2 / logPartitionRadius alpha sigmaMax T) + alpha / 2 +
        c / Real.sqrt T) := by
  let f_star : linRewardClass (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) phi :=
    ⟨linRewardFn phi θ_star, mem_linRewardClass_iff.mpr ⟨θ_star, hθ_star, rfl⟩⟩
  have hℱ : ∀ f ∈ linRewardClass (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) phi,
      ∀ z : 𝒳 × 𝒜, |f z| ≤ 1 := by
    intro f hf z
    obtain ⟨θ, hθ, rfl⟩ := mem_linRewardClass_iff.mp hf
    have hθ_norm : ‖θ‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hθ
    rw [linRewardFn_def, ← Real.norm_eq_abs]
    exact (norm_inner_le_norm θ (phi z)).trans
      ((mul_le_mul_of_nonneg_left (hphi z) (norm_nonneg θ)).trans (by linarith))
  have hδ_pos : 0 < logPartitionRadius alpha sigmaMax T :=
    logPartitionRadius_pos hT halpha_pos hsigmaMax
  have hδ_le : logPartitionRadius alpha sigmaMax T ≤ 2 := by
    rw [logPartitionRadius_def]
    have hT_one : (1 : ℝ) ≤ T := by exact_mod_cast hT
    have h1 : alpha ^ 2 / (2 * (T : ℝ)) ≤ 1 / 2 := by
      have ha : alpha ^ 2 ≤ 1 := by nlinarith
      exact div_le_div₀ (by norm_num) ha (by positivity) (by linarith)
    have hmin_nonneg : 0 ≤ min (1 : ℝ) sigmaMax⁻¹ :=
      (lt_min zero_lt_one (inv_pos.mpr hsigmaMax)).le
    have hmin : min (1 : ℝ) sigmaMax⁻¹ ≤ 1 := min_le_left _ _
    have hprod : alpha ^ 2 / (2 * (T : ℝ)) * min (1 : ℝ) sigmaMax⁻¹ ≤ (1 / 2) * 1 :=
      mul_le_mul h1 hmin hmin_nonneg (by norm_num)
    linarith
  have hmu_pos : 0 < (logPartitionRadius alpha sigmaMax T / 2) ^ d :=
    pow_pos (half_pos hδ_pos) d
  have hmu_le := linearUnitBallPrior_supNormBall_ge hphi hθ_star hδ_pos hδ_le
  have hprob : IsProbabilityMeasure (linearUnitBallPrior d phi) :=
    isProbabilityMeasure_linearUnitBallPrior d phi
  have hlog_eq : Real.log (1 / (logPartitionRadius alpha sigmaMax T / 2) ^ d) =
      (d : ℝ) * Real.log (2 / logPartitionRadius alpha sigmaMax T) := by
    rw [one_div, ← inv_pow, inv_div, Real.log_pow]
  rw [logPartitionMax_le_iff]
  refine ⟨le_max_left _ _, fun t ↦ ?_⟩
  refine (logPartitionStep_le_of_supNormBall_abs_le_one hℱ f_star halpha_pos halpha_le hc
    hsigmaMax hsigma_nonneg hsigma_le hball_meas hmu_pos hmu_le actSet x a r eps hr G hG_le
    heps_meas hsub t (hact_ne t) (hmeas_cent t)).trans ?_
  rw [hlog_eq]
  exact le_max_right _ _

/-- Countable context-action specialization of `logPartitionMax_le_linearUnitBallPrior`, discharging
measurability of `supNormBall` automatically via `measurableSet_supNormBall_of_countable`. -/
theorem logPartitionMax_le_linearUnitBallPrior_of_countable [mΩ : MeasurableSpace Ω]
    [Countable (𝒳 × 𝒜)] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {phi : 𝒳 × 𝒜 → EuclideanSpace ℝ (Fin d)} (hphi : ∀ z : 𝒳 × 𝒜, ‖phi z‖ ≤ 1)
    {θ_star : EuclideanSpace ℝ (Fin d)}
    (hθ_star : θ_star ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
    {alpha c sigmaMax : ℝ} (halpha_pos : 0 < alpha) (halpha_le : alpha ≤ 1)
    (hc : 0 ≤ c) (hsigmaMax : 0 < sigmaMax) {sigma : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hsigma_nonneg : ∀ s : Fin T, 0 ≤ sigma s.1) (hsigma_le : ∀ s : Fin T, sigma s.1 ≤ sigmaMax)
    (actSet : Fin T → 𝒳 → Set 𝒜) (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜)
    (r eps : Fin T → Ω → ℝ)
    (hr : ∀ s : Fin T, ∀ ω, r s ω = linRewardFn phi θ_star (x s ω, a s ω) + eps s ω)
    (G : Fin T → MeasurableSpace Ω) (hG_le : ∀ s : Fin T, G s ≤ mΩ)
    (heps_meas : ∀ s : Fin T, AEStronglyMeasurable (eps s) P)
    (hsub : ∀ s : Fin T, IsCondSubgaussianNoise (G s) (eps s) (sigma s.1 ^ 2) P)
    (hact_ne : ∀ t ω, (actSet t (x t ω)).Nonempty)
    (hmeas_cent : ∀ t ω,
      AEMeasurable (fgtsVaCenteredPotential
        (ℱ := linRewardClass (Metric.closedBall 0 1) phi)
        ⟨linRewardFn phi θ_star, mem_linRewardClass_iff.mpr ⟨θ_star, hθ_star, rfl⟩⟩
        alpha c sigma actSet x a r t ω) (linearUnitBallPrior d phi)) :
    logPartitionMax P (linearUnitBallPrior d phi)
        ⟨linRewardFn phi θ_star, mem_linRewardClass_iff.mpr ⟨θ_star, hθ_star, rfl⟩⟩
        alpha c sigma actSet x a r ≤
      max 1 ((d : ℝ) * Real.log (2 / logPartitionRadius alpha sigmaMax T) + alpha / 2 +
        c / Real.sqrt T) :=
  logPartitionMax_le_linearUnitBallPrior hphi hθ_star halpha_pos halpha_le hc hsigmaMax hT
    hsigma_nonneg hsigma_le
    (measurableSet_supNormBall_of_countable (linRewardClass (Metric.closedBall 0 1) phi) _ _)
    actSet x a r eps hr G hG_le heps_meas hsub hact_ne hmeas_cent

end LinearLogPartition

end Papers.arxiv_2511_02123
