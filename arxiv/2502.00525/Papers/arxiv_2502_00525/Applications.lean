module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio López-Rivera, Pedro Pérez-Aros,
   Emilio Vilches, "A Projected Variable Smoothing for Weakly Convex Optimization and Supremum
   Functions", arXiv:2502.00525, https://arxiv.org/abs/2502.00525. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2502_00525.Convergence
public import Papers.arxiv_2502_00525.PenaltyAndRegularizers
public import Papers.arxiv_2502_00525.SupremumProximal
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Applications: Distributionally Robust Optimization, Max Dispersion, and Algorithms 3 and 4

Formalizes Sections 6.1, 6.3, and 7 of López-Rivera, Pérez-Aros, and Vilches
(`arXiv:2502.00525`), proved under standard Lean axioms:

- **Section 6.1 (Distributionally Robust Optimization)**: discrete DRO reduction from
  `\eqref{dro_cont}` to `\eqref{dro_disc}` (`droProbVec_mem_probSimplex`, `integral_dro_eq_sum`),
  lower semicontinuity of the DRO supremum (`droSupFun`, `lowerSemicontinuous_droSupFun`),
  coercivity and existence of solutions to penalized affine-quadratic DRO `\eqref{dro_disc_4}`
  (`tendsto_dro_affQuad_cocompact`, `exists_isMinOn_dro_affQuad`), and the multi-scenario
  risk-averse DRO model `\eqref{prob_risk_averse}`–`\eqref{prob_risk_averse_3}` (on canonical
  `Optimization.productSet`, `tendsto_riskAverse_quad_cocompact`,
  `exists_isMinOn_riskAverse_quad`).
- **Section 6.3 (Max Dispersion Problems)**: existence of maximizers for `\eqref{max_dis}`
  (`maxDispObj`, `exists_isMaxOn_maxDispObj`), equivalence with `\eqref{max_dis_2}` and
  `\eqref{fun_g_til_1}` (`maxDispNegObj`, `maxDispNegObj_eq_affQuadSupFun`,
  `isWeaklyConvex_maxDispNegObj`), coercivity and existence of solutions for `\eqref{app_w_1}`
  (`exists_isMinOn_maxDisp_penalized1`), subspace kernel representation and Moore--Penrose
  projection (`exists_ker_eq_submodule`, `starProjection_ker_eq_sub_moorePenroseInverse`), and
  the equivalent diagonal formulation `\eqref{app_w_2}` (`prodSubspace`, `diagSubspace`,
  `maxDispH`, `isMinOn_maxDisp2_iff_isMinOn_maxDisp1`, `exists_isMinOn_maxDisp_penalized2`,
  `starProjection_prodSubspace`, `starProjection_diagSubspace`).
- **Section 7 (Algorithms 3 and 4 and Ball Objective)**: explicit gradient/smoothness of `maxDispH`
  (`hasGradientAt_maxDispH`, `hasLipschitzGrad_maxDispH`), exact equivalences of Algorithms 3
  and 4 with Algorithm 1 (`pvsSeq`)
  (`algMaxDisp1Seq_eq_pvsSeq`, `algMaxDisp2Seq_eq_pvsSeq`), and the closed-ball objective
  formula (`infDist_closedBall_zero`, `maxDisp_closedBall_obj_eq`).

## Main declarations

- `Papers.arxiv_2502_00525.droProbVec`, `Papers.arxiv_2502_00525.droProbVec_mem_probSimplex`,
  `Papers.arxiv_2502_00525.integral_dro_eq_sum`, `Papers.arxiv_2502_00525.droSupFun`,
  `Papers.arxiv_2502_00525.lowerSemicontinuous_droSupFun`,
  `Papers.arxiv_2502_00525.tendsto_dro_affQuad_cocompact`,
  `Papers.arxiv_2502_00525.exists_isMinOn_dro_affQuad`.
- `Papers.arxiv_2502_00525.isCompact_productSet`,
  `Papers.arxiv_2502_00525.tendsto_riskAverse_quad_cocompact`,
  `Papers.arxiv_2502_00525.exists_isMinOn_riskAverse_quad`.
- `Papers.arxiv_2502_00525.maxDispObj`, `Papers.arxiv_2502_00525.maxDispNegObj`,
  `Papers.arxiv_2502_00525.exists_isMaxOn_maxDispObj`,
  `Papers.arxiv_2502_00525.maxDispNegObj_eq_affQuadSupFun`,
  `Papers.arxiv_2502_00525.exists_isMinOn_maxDisp_penalized1`,
  `Papers.arxiv_2502_00525.exists_ker_eq_submodule`,
  `Papers.arxiv_2502_00525.starProjection_ker_eq_sub_moorePenroseInverse`,
  `Papers.arxiv_2502_00525.prodSubspace`, `Papers.arxiv_2502_00525.diagSubspace`,
  `Papers.arxiv_2502_00525.maxDispH`,
  `Papers.arxiv_2502_00525.isMinOn_maxDisp2_iff_isMinOn_maxDisp1`,
  `Papers.arxiv_2502_00525.exists_isMinOn_maxDisp_penalized2`,
  `Papers.arxiv_2502_00525.starProjection_prodSubspace`,
  `Papers.arxiv_2502_00525.starProjection_diagSubspace`.
- `Papers.arxiv_2502_00525.algMaxDisp1Seq`,
  `Papers.arxiv_2502_00525.algMaxDisp1Seq_eq_pvsSeq`,
  `Papers.arxiv_2502_00525.maxDispHGrad`, `Papers.arxiv_2502_00525.hasGradientAt_maxDispH`,
  `Papers.arxiv_2502_00525.hasLipschitzGrad_maxDispH`,
  `Papers.arxiv_2502_00525.algMaxDisp2Seq`,
  `Papers.arxiv_2502_00525.algMaxDisp2Seq_eq_pvsSeq`,
  `Papers.arxiv_2502_00525.infDist_closedBall_zero`,
  `Papers.arxiv_2502_00525.maxDisp_closedBall_obj_eq`.

## Source correspondence

- Section 6.1: `\eqref{dro_cont}`, `\eqref{dro_disc}`, `\eqref{dro_disc_2}`,
  `\eqref{dro_disc_4}`, `\eqref{prob_risk_averse}`, `\eqref{prob_risk_averse_2}`,
  `\eqref{prob_risk_averse_3}`.
- Section 6.3: `\eqref{max_dis}`, `\eqref{max_dis_2}`, `\eqref{pen_max_dis}`,
  `\eqref{app_w_1}`, `\eqref{fun_g_til_1}`, `\eqref{app_w_2}`, `\eqref{fun_g_1}`.
- Section 7: Algorithm 3, Algorithm 4, and the closed-ball objective `F_λ`.
-/

namespace Papers.arxiv_2502_00525

open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Gradient
open Set Filter MeasureTheory PaperLib

public section

noncomputable section

/-! ### Private Coercivity, Continuity, and Simplex Helpers -/

private lemma nonempty_probSimplex (N : ℕ) [NeZero N] :
    (Convex.probSimplex (Fin N)).Nonempty :=
  ⟨EuclideanSpace.single 0 1, single_mem_probSimplex 0⟩

private lemma infDist_sq_ge_of_subset_closedBall {E : Type*} [NormedAddCommGroup E]
    {B : Set E} (hBne : B.Nonempty) {R : ℝ} (hR : 0 ≤ R) (hB : B ⊆ Metric.closedBall 0 R)
    (x : E) : ‖x‖ ^ 2 - 2 * R * ‖x‖ ≤ Metric.infDist x B ^ 2 := by
  have hd_nn : 0 ≤ Metric.infDist x B := Metric.infDist_nonneg
  by_cases hRx : R ≤ ‖x‖
  · have hle : ‖x‖ - R ≤ Metric.infDist x B := by
      refine (Metric.le_infDist hBne).2 fun y hy ↦ ?_
      have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hB hy
      rw [dist_eq_norm]; linarith [norm_sub_norm_le x y]
    have hsq : (‖x‖ - R) ^ 2 ≤ Metric.infDist x B ^ 2 := by nlinarith
    nlinarith [sq_nonneg R]
  · push Not at hRx
    nlinarith [norm_nonneg x, sq_nonneg (Metric.infDist x B)]

private lemma tendsto_quad_norm_cocompact_atTop {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {a b c : ℝ} (ha : 0 < a) :
    Tendsto (fun x : E ↦ a * ‖x‖ ^ 2 + b * ‖x‖ + c) (Filter.cocompact E) Filter.atTop := by
  have hpoly : Tendsto (fun t : ℝ ↦ a * t ^ 2 + b * t + c) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    refine ⟨max 1 ((|b| + |M - c|) / a), fun t ht ↦ ?_⟩
    have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
    have ht2 : |b| + |M - c| ≤ a * t := by
      have h := (le_max_right 1 _).trans ht
      rwa [div_le_iff₀ ha, mul_comm] at h
    have hlin : |M - c| ≤ a * t + b := by linarith [neg_abs_le b]
    have hmul : |M - c| ≤ t * (a * t + b) := by
      calc |M - c| = 1 * |M - c| := (one_mul _).symm
        _ ≤ t * (a * t + b) := mul_le_mul ht1 hlin (abs_nonneg _) (by linarith)
    have hMc : M - c ≤ |M - c| := le_abs_self _
    nlinarith
  exact hpoly.comp tendsto_norm_cocompact_atTop

private lemma exists_isMinOn_of_lsc_cocompact {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {S : Set E} (hScl : IsClosed S) (hSne : S.Nonempty) {φ : E → ℝ}
    (hφ : LowerSemicontinuous φ) (hcoer : Tendsto φ (Filter.cocompact E) Filter.atTop) :
    ∃ xStar ∈ S, IsMinOn φ S xStar := by
  obtain ⟨x₀, hx₀⟩ := hSne
  obtain ⟨K, hKcmp, hKsub⟩ := Filter.mem_cocompact.1 (hcoer (Filter.mem_atTop (φ x₀)))
  obtain ⟨R, hKR⟩ := hKcmp.isBounded.subset_closedBall (0 : E)
  let R' : ℝ := max R ‖x₀‖
  have hx₀_ball : x₀ ∈ Metric.closedBall (0 : E) R' := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact le_max_right R ‖x₀‖
  have hK_ball : K ⊆ Metric.closedBall (0 : E) R' :=
    hKR.trans (Metric.closedBall_subset_closedBall (le_max_left R ‖x₀‖))
  have hne : (S ∩ Metric.closedBall (0 : E) R').Nonempty := ⟨x₀, hx₀, hx₀_ball⟩
  obtain ⟨xStar, hxStar, hmin⟩ :=
    (hφ.lowerSemicontinuousOn (S ∩ Metric.closedBall (0 : E) R')).exists_isMinOn
      hne ((isCompact_closedBall (0 : E) R').inter_left hScl)
  refine ⟨xStar, hxStar.1, fun y hy ↦ ?_⟩
  by_cases hyB : y ∈ Metric.closedBall (0 : E) R'
  · exact hmin ⟨hy, hyB⟩
  · exact (hmin ⟨hx₀, hx₀_ball⟩).trans (hKsub fun h ↦ hyB (hK_ball h))

private lemma lsc_coe_ereal {H : Type*} [TopologicalSpace H] {g : H → ℝ}
    (hlsc : LowerSemicontinuous g) : LowerSemicontinuous (fun z ↦ (g z : EReal)) := by
  intro y a
  cases a with
  | bot => intro _; exact Filter.Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
  | top => intro h; exact absurd h not_top_lt
  | coe r =>
    intro h
    exact (hlsc y r (EReal.coe_lt_coe_iff.1 h)).mono fun _ hx ↦ EReal.coe_lt_coe_iff.2 hx

private lemma lsc_const_mul {H : Type*} [TopologicalSpace H] {c : ℝ} (hc : 0 ≤ c) {g : H → ℝ}
    (hg : LowerSemicontinuous g) : LowerSemicontinuous (fun x ↦ c * g x) := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simpa using lowerSemicontinuous_const
  · intro x a ha
    have hax : a / c < g x := (div_lt_iff₀' hcpos).2 ha
    exact (hg x (a / c) hax).mono fun y hy ↦ (div_lt_iff₀' hcpos).1 hy

private lemma dro_preimage_partition {Ω : Type*} [MeasurableSpace Ω] {m N : ℕ}
    {ξ : Ω → EuclideanSpace ℝ (Fin m)} (hξ_meas : Measurable ξ)
    {ξ_pts : Fin N → EuclideanSpace ℝ (Fin m)} (hinj : Function.Injective ξ_pts)
    (hsupp : ∀ ω, ∃ i : Fin N, ξ ω = ξ_pts i) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin N))) (fun i ↦ ξ ⁻¹' {ξ_pts i}) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin N)), MeasurableSet (ξ ⁻¹' {ξ_pts i})) ∧
      (⋃ i ∈ (Finset.univ : Finset (Fin N)), ξ ⁻¹' {ξ_pts i}) = Set.univ := by
  refine ⟨?_, fun i _ ↦ hξ_meas (measurableSet_singleton (ξ_pts i)), ?_⟩
  · intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro ω hωi hωj
    exact hij (hinj (hωi.symm.trans hωj))
  · ext ω
    simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_preimage, Set.mem_singleton_iff,
      exists_prop, true_and, Set.mem_univ, iff_true]
    exact hsupp ω

/-! ### Part 1: Section 6.1 — Distributionally Robust Optimization -/

section DRO

/-- Discrete probability weight vector `p_i = ℙ(ξ⁻¹({ξ_i}))` induced by a finite-support random
vector `ξ` (Section 6.1, `\eqref{dro_cont}` to `\eqref{dro_disc}`). -/
def droProbVec {Ω : Type*} [MeasurableSpace Ω] {m N : ℕ} (ℙ : Measure Ω)
    (ξ : Ω → EuclideanSpace ℝ (Fin m)) (ξ_pts : Fin N → EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i : Fin N ↦ (ℙ (ξ ⁻¹' {ξ_pts i})).toReal

/-- Definitional unfolding of `droProbVec`. -/
theorem droProbVec_def {Ω : Type*} [MeasurableSpace Ω] {m N : ℕ} (ℙ : Measure Ω)
    (ξ : Ω → EuclideanSpace ℝ (Fin m)) (ξ_pts : Fin N → EuclideanSpace ℝ (Fin m)) :
    droProbVec ℙ ξ ξ_pts = WithLp.toLp 2 fun i : Fin N ↦ (ℙ (ξ ⁻¹' {ξ_pts i})).toReal := by
  rfl

/-- Coordinate evaluation of `droProbVec`. -/
@[simp]
theorem droProbVec_apply {Ω : Type*} [MeasurableSpace Ω] {m N : ℕ} (ℙ : Measure Ω)
    (ξ : Ω → EuclideanSpace ℝ (Fin m)) (ξ_pts : Fin N → EuclideanSpace ℝ (Fin m)) (i : Fin N) :
    droProbVec ℙ ξ ξ_pts i = (ℙ (ξ ⁻¹' {ξ_pts i})).toReal := by
  rfl

/-- The pushforward weights `p_i = ℙ(ξ = ξ_i)` of a random vector supported on the distinct
points `ξ_pts` lie in the probability simplex `Convex.probSimplex (Fin N)` (Section 6.1). -/
theorem droProbVec_mem_probSimplex {Ω : Type*} [MeasurableSpace Ω] {m N : ℕ}
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {ξ : Ω → EuclideanSpace ℝ (Fin m)} (hξ_meas : Measurable ξ)
    {ξ_pts : Fin N → EuclideanSpace ℝ (Fin m)} (hinj : Function.Injective ξ_pts)
    (hsupp : ∀ ω, ∃ i : Fin N, ξ ω = ξ_pts i) :
    droProbVec ℙ ξ ξ_pts ∈ Convex.probSimplex (Fin N) := by
  rw [Convex.mem_probSimplex_iff]
  refine ⟨fun i ↦ by rw [droProbVec_apply]; exact ENNReal.toReal_nonneg, ?_⟩
  simp only [droProbVec_apply]
  obtain ⟨hdisj, hmeas, hunion⟩ := dro_preimage_partition hξ_meas hinj hsupp
  have hsum_meas : ∑ i : Fin N, ℙ (ξ ⁻¹' {ξ_pts i}) = 1 := by
    rw [← MeasureTheory.measure_biUnion_finset hdisj hmeas, hunion, measure_univ]
  rw [← ENNReal.toReal_sum (fun i _ ↦ measure_ne_top ℙ _), hsum_meas, ENNReal.toReal_one]

/-- Discrete DRO expectation reduction (`\eqref{dro_cont}` to `\eqref{dro_disc}`, Section 6.1):
when `ξ` takes values in `{ξ_pts i | i : Fin N}` with injective `ξ_pts`,
`∫ ω, F x (ξ ω) ∂ℙ = ∑ i, (ℙ (ξ ⁻¹' {ξ_pts i})).toReal * F x (ξ_pts i)`. -/
theorem integral_dro_eq_sum {Ω : Type*} [MeasurableSpace Ω] {n m N : ℕ}
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {ξ : Ω → EuclideanSpace ℝ (Fin m)} (hξ_meas : Measurable ξ)
    {ξ_pts : Fin N → EuclideanSpace ℝ (Fin m)} (hinj : Function.Injective ξ_pts)
    (hsupp : ∀ ω, ∃ i : Fin N, ξ ω = ξ_pts i)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∫ ω, F x (ξ ω) ∂ℙ = ∑ i : Fin N, (ℙ (ξ ⁻¹' {ξ_pts i})).toReal * F x (ξ_pts i) := by
  obtain ⟨hdisj, hmeas, hunion⟩ := dro_preimage_partition hξ_meas hinj hsupp
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      IntegrableOn (fun ω ↦ F x (ξ ω)) (ξ ⁻¹' {ξ_pts i}) ℙ := fun i hi ↦
    (integrableOn_const (C := F x (ξ_pts i)) (hs := measure_ne_top ℙ _)).congr_fun
      (fun ω hω ↦ by simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω; rw [hω])
      (hmeas i hi)
  rw [← MeasureTheory.setIntegral_univ, ← hunion,
    MeasureTheory.integral_biUnion_finset Finset.univ hmeas hdisj hint]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hcongr : ∫ ω in ξ ⁻¹' {ξ_pts i}, F x (ξ ω) ∂ℙ =
      ∫ _ in ξ ⁻¹' {ξ_pts i}, F x (ξ_pts i) ∂ℙ :=
    MeasureTheory.setIntegral_congr_fun (hmeas i hi) fun ω hω ↦ by
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω; rw [hω]
  rw [hcongr, MeasureTheory.setIntegral_const, Measure.real_def, smul_eq_mul]

/-- The discrete DRO supremum objective `\widetilde{g}(x) = \sup_{p \in P} \sum_i p_i f_i(x)`
(Section 6.1, `\eqref{dro_disc_2}`). -/
def droSupFun {H : Type*} {N : ℕ} (P : Set (EuclideanSpace ℝ (Fin N)))
    (f : Fin N → H → ℝ) (x : H) : ℝ :=
  ⨆ p : P, ∑ i : Fin N, p.1 i * f i x

/-- Definitional unfolding of `droSupFun`. -/
theorem droSupFun_def {H : Type*} {N : ℕ} (P : Set (EuclideanSpace ℝ (Fin N)))
    (f : Fin N → H → ℝ) :
    droSupFun P f = fun x ↦ ⨆ p : P, ∑ i : Fin N, p.1 i * f i x := by
  rfl

/-- Evaluation simp lemma for `droSupFun`. -/
@[simp]
theorem droSupFun_apply {H : Type*} {N : ℕ} (P : Set (EuclideanSpace ℝ (Fin N)))
    (f : Fin N → H → ℝ) (x : H) :
    droSupFun P f x = ⨆ p : P, ∑ i : Fin N, p.1 i * f i x := by
  rfl

private lemma bddAbove_dro_terms {H : Type*} {N : ℕ} {P : Set (EuclideanSpace ℝ (Fin N))}
    (hPsub : P ⊆ Convex.probSimplex (Fin N)) (f : Fin N → H → ℝ) (x : H) :
    BddAbove (Set.range fun p : P ↦ ∑ i : Fin N, p.1 i * f i x) := by
  refine ⟨∑ i : Fin N, |f i x|, ?_⟩
  rintro _ ⟨p, rfl⟩
  have hp := hPsub p.2
  have hp_nn : ∀ i, 0 ≤ p.1 i := (Convex.mem_probSimplex_iff.1 hp).1
  exact Finset.sum_le_sum fun i _ ↦
    (mul_le_mul_of_nonneg_left (le_abs_self _) (hp_nn i)).trans <|
      (mul_le_mul_of_nonneg_right
        (Convex.coord_le_one_of_mem_probSimplex hp i) (abs_nonneg _)).trans_eq (one_mul _)

private lemma lowerSemicontinuous_finset_sum {H ι : Type*} [TopologicalSpace H]
    (s : Finset ι) (g : ι → H → ℝ) (hg : ∀ i ∈ s, LowerSemicontinuous (g i)) :
    LowerSemicontinuous (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lowerSemicontinuous_const
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, g i x) = fun x ↦ g a x + ∑ i ∈ s, g i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [heq]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Lower semicontinuity preservation for the discrete DRO supremum (Section 6.1,
`\eqref{dro_disc_2}`): if `P ⊆ Convex.probSimplex (Fin N)` is nonempty and each `f i` is lower
semicontinuous, then `droSupFun P f` is lower semicontinuous. -/
theorem lowerSemicontinuous_droSupFun {H : Type*} [TopologicalSpace H] {N : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin N))} (hPne : P.Nonempty)
    (hPsub : P ⊆ Convex.probSimplex (Fin N))
    {f : Fin N → H → ℝ} (hf : ∀ i : Fin N, LowerSemicontinuous (f i)) :
    LowerSemicontinuous (droSupFun P f) := by
  have : Nonempty P := hPne.to_subtype
  intro x a ha
  rw [droSupFun_apply] at ha
  obtain ⟨p, hp⟩ := exists_lt_of_lt_ciSup ha
  have hp_nn : ∀ i, 0 ≤ p.1 i := (Convex.mem_probSimplex_iff.1 (hPsub p.2)).1
  have hlsc_p : LowerSemicontinuous (fun y ↦ ∑ i : Fin N, p.1 i * f i y) :=
    lowerSemicontinuous_finset_sum Finset.univ _ fun i _ ↦ lsc_const_mul (hp_nn i) (hf i)
  exact (hlsc_p x a hp).mono fun y hy ↦ by
    change a < droSupFun P f y
    rw [droSupFun_apply]
    exact lt_of_lt_of_le hy (le_ciSup (bddAbove_dro_terms hPsub f y) p)

/-- Coercivity of the penalized affine-quadratic DRO objective `\eqref{dro_disc_4}` (Section 6.1):
for compact nonempty `B`, nonempty `P ⊆ Convex.probSimplex (Fin N)`, `σ > 0`, and `lam > 2σ`,
`x ↦ distSqPenalty B lam x + affQuadSupFun P a b σ x` tends to `+∞` along `cocompact`. -/
theorem tendsto_dro_affQuad_cocompact {n N : ℕ}
    {B : Set (EuclideanSpace ℝ (Fin n))} (hBcmp : IsCompact B) (hBne : B.Nonempty)
    {P : Set (EuclideanSpace ℝ (Fin N))} (hPne : P.Nonempty)
    (hPsub : P ⊆ Convex.probSimplex (Fin N))
    (a : Fin N → EuclideanSpace ℝ (Fin n)) (b : Fin N → ℝ)
    {σ lam : ℝ} (hσ : 0 < σ) (hlam : 2 * σ < lam) :
    Tendsto (fun x ↦ distSqPenalty B lam x + affQuadSupFun P a b σ x)
      (Filter.cocompact (EuclideanSpace ℝ (Fin n))) Filter.atTop := by
  obtain ⟨R₀, hBR₀⟩ := hBcmp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let R : ℝ := max R₀ 0
  have hBR : B ⊆ Metric.closedBall 0 R :=
    hBR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0))
  obtain ⟨p₀, hp₀⟩ := hPne
  have hp₀_nn : ∀ i, 0 ≤ p₀ i := (Convex.mem_probSimplex_iff.1 (hPsub hp₀)).1
  let C₁ : ℝ := ∑ i : Fin N, p₀ i * ‖a i‖
  let C₀ : ℝ := ∑ i : Fin N, p₀ i * b i
  have hlower : ∀ x : EuclideanSpace ℝ (Fin n),
      (lam / 2 - σ) * ‖x‖ ^ 2 + (-(lam * R + C₁)) * ‖x‖ + C₀ ≤
        distSqPenalty B lam x + affQuadSupFun P a b σ x := fun x ↦ by
    have hpen : (lam / 2) * (‖x‖ ^ 2 - 2 * R * ‖x‖) ≤ distSqPenalty B lam x := by
      rw [distSqPenalty_apply]
      exact mul_le_mul_of_nonneg_left
        (infDist_sq_ge_of_subset_closedBall hBne (le_max_right R₀ 0) hBR x) (by linarith)
    have hbdd : BddAbove (Set.range fun c : P ↦
        (∑ i : Fin N, c.1 i * (⟪a i, x⟫_ℝ + b i)) - σ * ‖x‖ ^ 2) := by
      refine ⟨(∑ i : Fin N, |⟪a i, x⟫_ℝ + b i|) - σ * ‖x‖ ^ 2, ?_⟩
      rintro _ ⟨c, rfl⟩
      have hc := hPsub c.2
      have hsum : ∑ i : Fin N, c.1 i * (⟪a i, x⟫_ℝ + b i) ≤ ∑ i : Fin N, |⟪a i, x⟫_ℝ + b i| :=
        Finset.sum_le_sum fun i _ ↦
          (mul_le_mul_of_nonneg_left (le_abs_self _)
            ((Convex.mem_probSimplex_iff.1 hc).1 i)).trans <|
            (mul_le_mul_of_nonneg_right (Convex.coord_le_one_of_mem_probSimplex hc i)
              (abs_nonneg _)).trans_eq (one_mul _)
      linarith
    have hsup : (∑ i : Fin N, p₀ i * (⟪a i, x⟫_ℝ + b i)) - σ * ‖x‖ ^ 2 ≤
        affQuadSupFun P a b σ x := by
      rw [affQuadSupFun_apply]; exact le_ciSup hbdd ⟨p₀, hp₀⟩
    have hlin : -C₁ * ‖x‖ + C₀ ≤ ∑ i : Fin N, p₀ i * (⟪a i, x⟫_ℝ + b i) := by
      have hsum_eq : -C₁ * ‖x‖ + C₀ = ∑ i : Fin N, p₀ i * (-(‖a i‖ * ‖x‖) + b i) := by
        dsimp only [C₁, C₀]
        rw [← Finset.sum_neg_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum_eq]
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hp₀_nn i)
      linarith [neg_abs_le ⟪a i, x⟫_ℝ, abs_real_inner_le_norm (a i) x]
    linarith
  exact Filter.tendsto_atTop_mono hlower
    (tendsto_quad_norm_cocompact_atTop (a := lam / 2 - σ) (b := -(lam * R + C₁)) (c := C₀)
      (by linarith))

/-- Existence of a minimizer for the penalized affine-quadratic DRO problem `\eqref{dro_disc_4}`
(Section 6.1): for compact nonempty `B`, nonempty `P ⊆ Convex.probSimplex (Fin N)`, `σ > 0`,
`lam > 2σ`, and any subspace `V ≤ ℝ^n`, `\eqref{dro_disc_4}` attains its minimum on `V`. -/
theorem exists_isMinOn_dro_affQuad {n N : ℕ}
    {B : Set (EuclideanSpace ℝ (Fin n))} (hBcmp : IsCompact B) (hBne : B.Nonempty)
    {P : Set (EuclideanSpace ℝ (Fin N))} (hPne : P.Nonempty)
    (hPsub : P ⊆ Convex.probSimplex (Fin N))
    (a : Fin N → EuclideanSpace ℝ (Fin n)) (b : Fin N → ℝ)
    {σ lam : ℝ} (hσ : 0 < σ) (hlam : 2 * σ < lam)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    ∃ xStar ∈ (V : Set (EuclideanSpace ℝ (Fin n))),
      IsMinOn (fun x ↦ distSqPenalty B lam x + affQuadSupFun P a b σ x)
        (V : Set (EuclideanSpace ℝ (Fin n))) xStar :=
  exists_isMinOn_of_lsc_cocompact V.isClosed_of_finiteDimensional ⟨0, V.zero_mem⟩
    ((lowerSemicontinuous_distSqPenalty B lam).add
      (lowerSemicontinuous_affQuadSupFun hPne hPsub a b σ))
    (tendsto_dro_affQuad_cocompact hBcmp hBne hPne hPsub a b hσ hlam)

/-! #### Multi-Scenario Risk-Averse DRO (`\eqref{prob_risk_averse}`–`\eqref{prob_risk_averse_3}`) -/

/-- `Optimization.productSet Q` is compact whenever each `Q i` is compact. -/
theorem isCompact_productSet {H : Type*} [NormedAddCommGroup H] {N : ℕ}
    {Q : Fin N → Set H} (hQcmp : ∀ i, IsCompact (Q i)) :
    IsCompact (Optimization.productSet Q) := by
  have himg : Optimization.productSet Q =
      (WithLp.toLp 2 : (∀ _ : Fin N, H) → PiLp 2 (fun _ : Fin N ↦ H)) ''
        Set.univ.pi Q := by
    ext x
    simp only [Optimization.mem_productSet_iff, Set.mem_image, Set.mem_pi, Set.mem_univ,
      forall_true_left]
    exact ⟨fun hx ↦ ⟨fun i ↦ x i, hx, rfl⟩, fun ⟨y, hy, hyx⟩ i ↦ hyx ▸ hy i⟩
  rw [himg]
  exact (isCompact_univ_pi hQcmp).image (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ H))

/-- Lower semicontinuity of the multi-scenario risk-averse DRO objective
`\eqref{prob_risk_averse_2}` (Section 6.1). -/
theorem lowerSemicontinuous_riskAverse_droSupFun {H : Type*} [NormedAddCommGroup H] {N : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin N))} (hPne : P.Nonempty)
    (hPsub : P ⊆ Convex.probSimplex (Fin N))
    {f : Fin N → H → ℝ} (hf : ∀ i : Fin N, LowerSemicontinuous (f i)) :
    LowerSemicontinuous (droSupFun P (fun i (x : PiLp 2 (fun _ : Fin N ↦ H)) ↦ f i (x i))) :=
  lowerSemicontinuous_droSupFun hPne hPsub fun i x a ha ↦
    (PiLp.continuous_apply 2 (fun _ : Fin N ↦ H) i).continuousAt.preimage_mem_nhds (hf i (x i) a ha)

/-- Coercivity of the penalized risk-averse quadratic DRO objective `\eqref{prob_risk_averse_3}`
(Section 6.1): for compact nonempty `Q i` and `lam > 2`,
`x ↦ distSqPenalty (Optimization.productSet Q) lam x + quadSupFun ξ x` tends to `+∞` along
`cocompact`. -/
theorem tendsto_riskAverse_quad_cocompact {n N : ℕ} [NeZero N]
    {Q : Fin N → Set (EuclideanSpace ℝ (Fin n))}
    (hQcmp : ∀ i, IsCompact (Q i)) (hQne : ∀ i, (Q i).Nonempty)
    (ξ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)))
    {lam : ℝ} (hlam : 2 < lam) :
    Tendsto (fun x ↦ distSqPenalty (Optimization.productSet Q) lam x + quadSupFun ξ x)
      (Filter.cocompact (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)))) Filter.atTop := by
  obtain ⟨R₀, hBR₀⟩ := (isCompact_productSet hQcmp).isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 0
  have hBR : Optimization.productSet Q ⊆ Metric.closedBall 0 R :=
    hBR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0))
  have hlower : ∀ x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)),
      (lam / 2 - 1) * ‖x‖ ^ 2 + (-(lam * R + 2 * ‖ξ‖)) * ‖x‖ + (-‖ξ‖ ^ 2) ≤
        distSqPenalty (Optimization.productSet Q) lam x + quadSupFun ξ x := fun x ↦ by
    have hpen : (lam / 2) * (‖x‖ ^ 2 - 2 * R * ‖x‖) ≤
        distSqPenalty (Optimization.productSet Q) lam x := by
      rw [distSqPenalty_apply]
      exact mul_le_mul_of_nonneg_left
        (infDist_sq_ge_of_subset_closedBall (Optimization.nonempty_productSet_iff.2 hQne)
          (le_max_right R₀ 0) hBR x)
        (by linarith)
    have hquad_ge : -‖x - ξ‖ ^ 2 ≤ quadSupFun ξ x := by
      rw [quadSupFun_eq_sup']
      have h0 : -‖x 0 - ξ 0‖ ^ 2 ≤
          Finset.univ.sup' Finset.univ_nonempty (fun i ↦ -‖x i - ξ i‖ ^ 2) :=
        Finset.le_sup' (fun i ↦ -‖x i - ξ i‖ ^ 2) (Finset.mem_univ (0 : Fin N))
      have hcoord_le : ‖x 0 - ξ 0‖ ^ 2 ≤ ‖x - ξ‖ ^ 2 := by
        have hsum : ‖x - ξ‖ ^ 2 = ∑ i : Fin N, ‖x i - ξ i‖ ^ 2 := by
          simpa using PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) (x - ξ)
        rw [hsum]
        exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖x i - ξ i‖) (Finset.mem_univ (0 : Fin N))
      linarith
    have htri : ‖x - ξ‖ ^ 2 ≤ (‖x‖ + ‖ξ‖) ^ 2 := by
      have h1 : ‖x - ξ‖ ≤ ‖x‖ + ‖ξ‖ := norm_sub_le x ξ
      nlinarith [norm_nonneg (x - ξ), norm_nonneg x, norm_nonneg ξ]
    linarith
  exact Filter.tendsto_atTop_mono hlower
    (tendsto_quad_norm_cocompact_atTop (a := lam / 2 - 1) (b := -(lam * R + 2 * ‖ξ‖))
      (c := -‖ξ‖ ^ 2) (by linarith))

/-- Existence of a minimizer for the penalized risk-averse quadratic DRO problem
`\eqref{prob_risk_averse_3}` (Section 6.1): for compact nonempty `Q i`, `lam > 2`, and any
nonanticipative subspace `NSub`, `\eqref{prob_risk_averse_3}` attains its minimum on `NSub`. -/
theorem exists_isMinOn_riskAverse_quad {n N : ℕ} [NeZero N]
    {Q : Fin N → Set (EuclideanSpace ℝ (Fin n))}
    (hQcmp : ∀ i, IsCompact (Q i)) (hQne : ∀ i, (Q i).Nonempty)
    (ξ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)))
    {lam : ℝ} (hlam : 2 < lam)
    (NSub : Submodule ℝ (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)))) :
    ∃ xStar ∈ (NSub : Set (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)))),
      IsMinOn (fun x ↦ distSqPenalty (Optimization.productSet Q) lam x + quadSupFun ξ x)
        (NSub : Set (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)))) xStar :=
  exists_isMinOn_of_lsc_cocompact NSub.isClosed_of_finiteDimensional ⟨0, NSub.zero_mem⟩
    ((lowerSemicontinuous_distSqPenalty (Optimization.productSet Q) lam).add
      (lowerSemicontinuous_quadSupFun ξ))
    (tendsto_riskAverse_quad_cocompact hQcmp hQne ξ hlam)

end DRO

/-! ### Part 2: Section 6.3 — Max Dispersion Problems -/

section MaxDispersion

/-- Max dispersion objective `x ↦ min_{1 ≤ i ≤ N} ‖x - u_i‖²` from `\eqref{max_dis}`
(Section 6.3). -/
def maxDispObj {H : Type*} [NormedAddCommGroup H] {N : ℕ} [NeZero N]
    (u : Fin N → H) (x : H) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i : Fin N ↦ ‖x - u i‖ ^ 2)

/-- Definitional unfolding of `maxDispObj`. -/
theorem maxDispObj_def {H : Type*} [NormedAddCommGroup H] {N : ℕ} [NeZero N] (u : Fin N → H) :
    maxDispObj u = fun x ↦
      Finset.univ.inf' Finset.univ_nonempty (fun i : Fin N ↦ ‖x - u i‖ ^ 2) := by
  rfl

/-- Evaluation simp lemma for `maxDispObj`. -/
@[simp]
theorem maxDispObj_apply {H : Type*} [NormedAddCommGroup H] {N : ℕ} [NeZero N]
    (u : Fin N → H) (x : H) :
    maxDispObj u x = Finset.univ.inf' Finset.univ_nonempty (fun i : Fin N ↦ ‖x - u i‖ ^ 2) := by
  rfl

/-- Negated max dispersion objective `x ↦ max_{1 ≤ i ≤ N} (-‖x - u_i‖²)` from `\eqref{max_dis_2}`
(Section 6.3). -/
def maxDispNegObj {H : Type*} [NormedAddCommGroup H] {N : ℕ} [NeZero N]
    (u : Fin N → H) (x : H) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N ↦ -‖x - u i‖ ^ 2)

/-- Definitional unfolding of `maxDispNegObj`. -/
theorem maxDispNegObj_def {H : Type*} [NormedAddCommGroup H] {N : ℕ} [NeZero N]
    (u : Fin N → H) :
    maxDispNegObj u = fun x ↦
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N ↦ -‖x - u i‖ ^ 2) := by
  rfl

/-- Evaluation simp lemma for `maxDispNegObj`. -/
@[simp]
theorem maxDispNegObj_apply {H : Type*} [NormedAddCommGroup H] {N : ℕ} [NeZero N]
    (u : Fin N → H) (x : H) :
    maxDispNegObj u x = Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N ↦ -‖x - u i‖ ^ 2) := by
  rfl

/-- Relation `maxDispNegObj u x = -maxDispObj u x`. -/
theorem maxDispNegObj_eq_neg_maxDispObj {H : Type*} [NormedAddCommGroup H] {N : ℕ} [NeZero N]
    (u : Fin N → H) (x : H) :
    maxDispNegObj u x = -maxDispObj u x := by
  rw [maxDispNegObj_apply, maxDispObj_apply]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun i _ ↦ neg_le_neg ?_
    exact Finset.inf'_le (fun j ↦ ‖x - u j‖ ^ 2) (Finset.mem_univ i)
  · rw [neg_le]
    refine Finset.le_inf' _ _ fun i _ ↦ ?_
    rw [← neg_le_neg_iff, neg_neg]
    exact Finset.le_sup' (fun j ↦ -‖x - u j‖ ^ 2) (Finset.mem_univ i)

private lemma continuous_finset_inf' {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.inf' hs (fun i ↦ f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
    by_cases hse : s.Nonempty
    · rw [show (fun x ↦ (insert a s).inf' hs (fun i ↦ f i x)) =
        fun x ↦ min (f a x) (s.inf' hse (fun i ↦ f i x)) by
        ext x; exact Finset.inf'_insert hse (fun i ↦ f i x)]
      exact (hf a (Finset.mem_insert_self a s)).min
        (ih hse fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.1 hse
      simpa using hf a (Finset.mem_insert_self a ∅)

/-- Continuity of `maxDispObj u` (Section 6.3). -/
theorem continuous_maxDispObj {H : Type*} [NormedAddCommGroup H] {N : ℕ} [NeZero N]
    (u : Fin N → H) : Continuous (maxDispObj u) := by
  rw [maxDispObj_def]
  exact continuous_finset_inf' Finset.univ Finset.univ_nonempty _ fun i _ ↦
    ((continuous_id.sub continuous_const).norm).pow 2

/-- Continuity of `maxDispNegObj u` (Section 6.3). -/
theorem continuous_maxDispNegObj {H : Type*} [NormedAddCommGroup H] {N : ℕ} [NeZero N]
    (u : Fin N → H) : Continuous (maxDispNegObj u) := by
  have heq : maxDispNegObj u = fun x ↦ -maxDispObj u x :=
    funext (maxDispNegObj_eq_neg_maxDispObj u)
  rw [heq]; exact (continuous_maxDispObj u).neg

/-- Existence of solutions to the max dispersion problem `\eqref{max_dis}` on any nonempty
compact subset `S` (Section 6.3). -/
theorem exists_isMaxOn_maxDispObj {H : Type*} [NormedAddCommGroup H] {N : ℕ} [NeZero N]
    (u : Fin N → H) {S : Set H} (hScmp : IsCompact S) (hSne : S.Nonempty) :
    ∃ xStar ∈ S, IsMaxOn (maxDispObj u) S xStar :=
  hScmp.exists_isMaxOn hSne (continuous_maxDispObj u).continuousOn

/-- Equivalence between maximizing `\eqref{max_dis}` and minimizing `\eqref{max_dis_2}`
(Section 6.3). -/
theorem isMaxOn_maxDispObj_iff_isMinOn_maxDispNegObj {H : Type*} [NormedAddCommGroup H]
    {N : ℕ} [NeZero N] (u : Fin N → H) (S : Set H) (x : H) :
    IsMaxOn (maxDispObj u) S x ↔ IsMinOn (maxDispNegObj u) S x := by
  constructor
  · intro h y hy
    change maxDispNegObj u x ≤ maxDispNegObj u y
    rw [maxDispNegObj_eq_neg_maxDispObj, maxDispNegObj_eq_neg_maxDispObj]
    exact neg_le_neg (h hy)
  · intro h y hy
    change maxDispObj u y ≤ maxDispObj u x
    have h' : maxDispNegObj u x ≤ maxDispNegObj u y := h hy
    rw [maxDispNegObj_eq_neg_maxDispObj, maxDispNegObj_eq_neg_maxDispObj] at h'
    exact neg_le_neg_iff.1 h'

/-- Exact affine-quadratic identity `\eqref{fun_g_til_1}` (Section 6.3):
`maxDispNegObj u x` equals `affQuadSupFun (Convex.probSimplex (Fin N))` with
`a_i = 2 • u_i`, `b_i = -‖u_i‖²`, and `σ = 1`. -/
theorem maxDispNegObj_eq_affQuadSupFun {n N : ℕ} [NeZero N]
    (u : Fin N → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    maxDispNegObj u x = affQuadSupFun (Convex.probSimplex (Fin N))
      (fun i ↦ (2 : ℝ) • u i) (fun i ↦ -‖u i‖ ^ 2) 1 x := by
  have hterm : ∀ i : Fin N,
      ⟪(2 : ℝ) • u i, x⟫_ℝ + (-‖u i‖ ^ 2) - ‖x‖ ^ 2 = -‖x - u i‖ ^ 2 := fun i ↦ by
    rw [norm_sub_sq_real, real_inner_smul_left, real_inner_comm]; ring
  have hp_eq : ∀ p : Convex.probSimplex (Fin N),
      (∑ i : Fin N, p.1 i * (⟪(2 : ℝ) • u i, x⟫_ℝ + (-‖u i‖ ^ 2))) - 1 * ‖x‖ ^ 2 =
        ∑ i : Fin N, p.1 i * (-‖x - u i‖ ^ 2) := fun p ↦ by
    have hp := Convex.mem_probSimplex_iff.1 p.2
    have hx : (1 : ℝ) * ‖x‖ ^ 2 = ∑ i : Fin N, p.1 i * ‖x‖ ^ 2 := by
      rw [← Finset.sum_mul, hp.2]
    rw [hx, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_sub, hterm i]
  have : Nonempty (Convex.probSimplex (Fin N)) := (nonempty_probSimplex N).to_subtype
  set M : ℝ := maxDispNegObj u x
  have hle : ∀ p : Convex.probSimplex (Fin N),
      (∑ i : Fin N, p.1 i * (⟪(2 : ℝ) • u i, x⟫_ℝ + (-‖u i‖ ^ 2))) - 1 * ‖x‖ ^ 2 ≤ M := fun p ↦ by
    have hp := Convex.mem_probSimplex_iff.1 p.2
    rw [hp_eq p]
    calc ∑ i : Fin N, p.1 i * (-‖x - u i‖ ^ 2)
        ≤ ∑ i : Fin N, p.1 i * M := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun j ↦ -‖x - u j‖ ^ 2) (Finset.mem_univ i)) (hp.1 i)
      _ = (∑ i : Fin N, p.1 i) * M := (Finset.sum_mul _ _ _).symm
      _ = M := by rw [hp.2, one_mul]
  have hbdd : BddAbove (Set.range fun p : Convex.probSimplex (Fin N) ↦
      (∑ i : Fin N, p.1 i * (⟪(2 : ℝ) • u i, x⟫_ℝ + (-‖u i‖ ^ 2))) - 1 * ‖x‖ ^ 2) :=
    ⟨M, by rintro _ ⟨p, rfl⟩; exact hle p⟩
  rw [affQuadSupFun_apply]
  refine le_antisymm ?_ (ciSup_le hle)
  dsimp only [M]; rw [maxDispNegObj_apply]
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  let ei : Convex.probSimplex (Fin N) := ⟨EuclideanSpace.single i 1, single_mem_probSimplex i⟩
  have hei : (∑ j : Fin N, ei.1 j * (⟪(2 : ℝ) • u j, x⟫_ℝ + (-‖u j‖ ^ 2))) - 1 * ‖x‖ ^ 2 =
      -‖x - u i‖ ^ 2 := by
    rw [hp_eq ei]; simp [ei]
  rw [← hei]; exact le_ciSup hbdd ei

/-- `maxDispNegObj u` is `2`-weakly convex (Section 6.3, `\eqref{fun_g_til_1}`). -/
theorem isWeaklyConvex_maxDispNegObj {n N : ℕ} [NeZero N]
    (u : Fin N → EuclideanSpace ℝ (Fin n)) :
    NonsmoothOptimization.IsWeaklyConvex 2 (maxDispNegObj u) := by
  have heq : maxDispNegObj u =
      affQuadSupFun (Convex.probSimplex (Fin N)) (fun i ↦ (2 : ℝ) • u i) (fun i ↦ -‖u i‖ ^ 2) 1 :=
    funext (maxDispNegObj_eq_affQuadSupFun u)
  rw [heq]
  simpa using isWeaklyConvex_affQuadSupFun (nonempty_probSimplex N) (subset_refl _)
    (fun i ↦ (2 : ℝ) • u i) (fun i ↦ -‖u i‖ ^ 2) zero_lt_one

/-- Coercivity of the penalized max dispersion objective `\eqref{app_w_1}` for `lam > 2`
(Section 6.3). -/
theorem tendsto_maxDisp_penalized1_cocompact {n N : ℕ} [NeZero N]
    {B : Set (EuclideanSpace ℝ (Fin n))} (hBcmp : IsCompact B) (hBne : B.Nonempty)
    (u : Fin N → EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 2 < lam) :
    Tendsto (fun x ↦ distSqPenalty B lam x + maxDispNegObj u x)
      (Filter.cocompact (EuclideanSpace ℝ (Fin n))) Filter.atTop := by
  have heq : (fun x ↦ distSqPenalty B lam x + maxDispNegObj u x) =
      fun x ↦ distSqPenalty B lam x + affQuadSupFun (Convex.probSimplex (Fin N))
        (fun i ↦ (2 : ℝ) • u i) (fun i ↦ -‖u i‖ ^ 2) 1 x :=
    funext fun x ↦ by rw [maxDispNegObj_eq_affQuadSupFun]
  rw [heq]
  exact tendsto_dro_affQuad_cocompact hBcmp hBne (nonempty_probSimplex N) (subset_refl _)
    (fun i ↦ (2 : ℝ) • u i) (fun i ↦ -‖u i‖ ^ 2) zero_lt_one (by linarith)

/-- Existence of solutions to the penalized max dispersion problem `\eqref{app_w_1}` for `lam > 2`
(Section 6.3). -/
theorem exists_isMinOn_maxDisp_penalized1 {n N : ℕ} [NeZero N]
    {B : Set (EuclideanSpace ℝ (Fin n))} (hBcmp : IsCompact B) (hBne : B.Nonempty)
    (u : Fin N → EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 2 < lam)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    ∃ xStar ∈ (V : Set (EuclideanSpace ℝ (Fin n))),
      IsMinOn (fun x ↦ distSqPenalty B lam x + maxDispNegObj u x)
        (V : Set (EuclideanSpace ℝ (Fin n))) xStar := by
  have heq : (fun x ↦ distSqPenalty B lam x + maxDispNegObj u x) =
      fun x ↦ distSqPenalty B lam x + affQuadSupFun (Convex.probSimplex (Fin N))
        (fun i ↦ (2 : ℝ) • u i) (fun i ↦ -‖u i‖ ^ 2) 1 x :=
    funext fun x ↦ by rw [maxDispNegObj_eq_affQuadSupFun]
  rw [heq]
  exact exists_isMinOn_dro_affQuad hBcmp hBne (nonempty_probSimplex N) (subset_refl _)
    (fun i ↦ (2 : ℝ) • u i) (fun i ↦ -‖u i‖ ^ 2) zero_lt_one (by linarith) V

/-! #### Subspace Kernel Representation and Moore--Penrose Projection -/

/-- Every linear subspace `V ≤ ℝ^n` is the kernel of a linear map `R : ℝ^n →ₗ[ℝ] ℝ^n`
(Section 6.3, citing Rockafellar Theorem 1.4). -/
theorem exists_ker_eq_submodule {n : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    ∃ R : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n), LinearMap.ker R = V := by
  refine ⟨Vᗮ.starProjection.toLinearMap, ?_⟩
  ext x
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]

/-- Moore--Penrose projection formula onto `ker R` (Section 6.3):
`P_{ker R}(x) = x - R† (R x)` for every linear map `R : ℝ^n →ₗ[ℝ] ℝ^m`. -/
theorem starProjection_ker_eq_sub_moorePenroseInverse {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    (LinearMap.ker R).starProjection x = x - R.moorePenroseInverse (R x) := by
  have hmp := R.isMoorePenroseInverse_moorePenroseInverse
  set y : EuclideanSpace ℝ (Fin n) := x - R.moorePenroseInverse (R x)
  have hy_mem : y ∈ LinearMap.ker R := by
    rw [LinearMap.mem_ker, map_sub, hmp.apply_apply_apply x, sub_self]
  have hsub_orth : R.moorePenroseInverse (R x) ∈ (LinearMap.ker R)ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro v hv
    have hsym := hmp.isSymmetric_comp' x v
    simp only [LinearMap.comp_apply] at hsym
    rw [hsym, LinearMap.mem_ker.1 hv, map_zero, inner_zero_right]
  have hdecomp : x = y + R.moorePenroseInverse (R x) := by dsimp only [y]; abel
  calc (LinearMap.ker R).starProjection x
      = (LinearMap.ker R).starProjection (y + R.moorePenroseInverse (R x)) := by rw [← hdecomp]
    _ = (LinearMap.ker R).starProjection y +
          (LinearMap.ker R).starProjection (R.moorePenroseInverse (R x)) := map_add _ _ _
    _ = y + 0 := by
        rw [(LinearMap.ker R).starProjection_eq_self_iff.2 hy_mem,
          (LinearMap.ker R).starProjection_apply_eq_zero_iff.2 hsub_orth]
    _ = y := add_zero y

/-! #### Equivalent Diagonal Formulation `\eqref{app_w_2}` -/

/-- Product subspace `V^N = {x ∈ H^N | ∀ i, x_i ∈ V}` (Section 6.3, `\eqref{app_w_2}`). -/
def prodSubspace {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    (V : Submodule ℝ H) (N : ℕ) : Submodule ℝ (PiLp 2 (fun _ : Fin N ↦ H)) where
  carrier := {x | ∀ i, x i ∈ V}
  add_mem' hx hy i := V.add_mem (hx i) (hy i)
  zero_mem' _ := V.zero_mem
  smul_mem' c _ hx i := V.smul_mem c (hx i)

/-- Definitional unfolding of `prodSubspace`. -/
theorem prodSubspace_def {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    (V : Submodule ℝ H) (N : ℕ) :
    (prodSubspace V N : Set (PiLp 2 (fun _ : Fin N ↦ H))) = {x | ∀ i, x i ∈ V} := by
  rfl

/-- Membership characterization of `prodSubspace`. -/
@[simp]
theorem mem_prodSubspace_iff {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    {V : Submodule ℝ H} {N : ℕ} {x : PiLp 2 (fun _ : Fin N ↦ H)} :
    x ∈ prodSubspace V N ↔ ∀ i, x i ∈ V := by
  rfl

/-- Diagonal subspace `\mathcal{D} = {x ∈ H^N | ∀ i j, x_i = x_j}` (Section 6.3,
`\eqref{app_w_2}`). -/
def diagSubspace (H : Type*) [NormedAddCommGroup H] [Module ℝ H] (N : ℕ) :
    Submodule ℝ (PiLp 2 (fun _ : Fin N ↦ H)) where
  carrier := {x | ∀ i j, x i = x j}
  add_mem' hx hy i j := by simp only [PiLp.add_apply, hx i j, hy i j]
  zero_mem' _ _ := rfl
  smul_mem' c _ hx i j := by simp only [PiLp.smul_apply, hx i j]

/-- Definitional unfolding of `diagSubspace`. -/
theorem diagSubspace_def (H : Type*) [NormedAddCommGroup H] [Module ℝ H] (N : ℕ) :
    (diagSubspace H N : Set (PiLp 2 (fun _ : Fin N ↦ H))) = {x | ∀ i j, x i = x j} := by
  rfl

/-- Membership characterization of `diagSubspace`. -/
@[simp]
theorem mem_diagSubspace_iff {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    {N : ℕ} {x : PiLp 2 (fun _ : Fin N ↦ H)} :
    x ∈ diagSubspace H N ↔ ∀ i j, x i = x j := by
  rfl

/-- Smooth term `H(x) = (λ / 2) d(x_0, B)²` in the diagonal formulation `\eqref{app_w_2}`
(Section 6.3). -/
def maxDispH {H : Type*} [NormedAddCommGroup H] {N : ℕ} [NeZero N]
    (B : Set H) (lam : ℝ) (x : PiLp 2 (fun _ : Fin N ↦ H)) : ℝ :=
  distSqPenalty B lam (x (0 : Fin N))

/-- Definitional unfolding of `maxDispH`. -/
theorem maxDispH_def {H : Type*} [NormedAddCommGroup H] {N : ℕ} [NeZero N]
    (B : Set H) (lam : ℝ) :
    maxDispH (N := N) B lam = fun x ↦ distSqPenalty B lam (x (0 : Fin N)) := by
  rfl

/-- Evaluation simp lemma for `maxDispH`. -/
@[simp]
theorem maxDispH_apply {H : Type*} [NormedAddCommGroup H] {N : ℕ} [NeZero N]
    (B : Set H) (lam : ℝ) (x : PiLp 2 (fun _ : Fin N ↦ H)) :
    maxDispH B lam x = distSqPenalty B lam (x (0 : Fin N)) := by
  rfl

/-- Solution equivalence between `\eqref{app_w_2}` and `\eqref{app_w_1}` (Section 6.3):
the constant tuple `(x, …, x)` minimizes `maxDispH B lam + quadSupFun u` on `V^N ∩ 𝒟` if and only
if `x` minimizes `distSqPenalty B lam + maxDispNegObj u` on `V`. -/
theorem isMinOn_maxDisp2_iff_isMinOn_maxDisp1 {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    {N : ℕ} [NeZero N] (B : Set H) (lam : ℝ) (u : Fin N → H) (V : Submodule ℝ H) (x : H) :
    IsMinOn (fun y ↦ maxDispH B lam y + quadSupFun (WithLp.toLp 2 u) y)
        ((prodSubspace V N ⊓ diagSubspace H N : Submodule ℝ _) : Set _)
        (WithLp.toLp 2 (fun _ : Fin N ↦ x)) ↔
      IsMinOn (fun z ↦ distSqPenalty B lam z + maxDispNegObj u z) (V : Set H) x := by
  have heval : ∀ z : H,
      maxDispH B lam (WithLp.toLp 2 (fun _ : Fin N ↦ z)) +
          quadSupFun (WithLp.toLp 2 u) (WithLp.toLp 2 (fun _ : Fin N ↦ z)) =
        distSqPenalty B lam z + maxDispNegObj u z := fun z ↦ by
    rw [maxDispH_apply, quadSupFun_eq_sup', maxDispNegObj_apply]
  constructor
  · intro hmin z hz
    change distSqPenalty B lam x + maxDispNegObj u x ≤ distSqPenalty B lam z + maxDispNegObj u z
    rw [← heval x, ← heval z]
    exact hmin ⟨fun _ ↦ hz, fun _ _ ↦ rfl⟩
  · intro hmin y hy
    change maxDispH B lam (WithLp.toLp 2 (fun _ : Fin N ↦ x)) +
        quadSupFun (WithLp.toLp 2 u) (WithLp.toLp 2 (fun _ : Fin N ↦ x)) ≤
      maxDispH B lam y + quadSupFun (WithLp.toLp 2 u) y
    have hy_eq : y = WithLp.toLp 2 (fun _ : Fin N ↦ y 0) := PiLp.ext fun i ↦ hy.2 i 0
    rw [hy_eq, heval x, heval (y 0)]
    exact hmin (hy.1 0)

/-- Coercivity of the objective of `\eqref{app_w_2}` on the diagonal subspace `\mathcal{D}` for
`lam > 2` (Section 6.3). -/
theorem tendsto_maxDisp2_on_diag_cocompact {n N : ℕ} [NeZero N]
    {B : Set (EuclideanSpace ℝ (Fin n))} (hBcmp : IsCompact B) (hBne : B.Nonempty)
    (u : Fin N → EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 2 < lam) :
    Tendsto (fun x : diagSubspace (EuclideanSpace ℝ (Fin n)) N ↦
        maxDispH B lam x.1 + quadSupFun (WithLp.toLp 2 u) x.1)
      (Filter.cocompact (diagSubspace (EuclideanSpace ℝ (Fin n)) N)) Filter.atTop := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have hcoer1 := tendsto_maxDisp_penalized1_cocompact hBcmp hBne u hlam
  rw [Filter.tendsto_atTop]
  intro M
  obtain ⟨K, hKcmp, hKsub⟩ := Filter.mem_cocompact.1 (hcoer1 (Filter.mem_atTop M))
  obtain ⟨R₀, hKR₀⟩ := hKcmp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let R : ℝ := max R₀ 0
  have hKR : K ⊆ Metric.closedBall 0 R :=
    hKR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0))
  refine Filter.mem_cocompact.2 ⟨Metric.closedBall 0 (Real.sqrt N * R),
    isCompact_closedBall _ _, fun x hx ↦ ?_⟩
  have hnorm_eq : ‖x‖ ^ 2 = (N : ℝ) * ‖x.1 0‖ ^ 2 := by
    change ‖x.1‖ ^ 2 = (N : ℝ) * ‖x.1 0‖ ^ 2
    have hsum : ‖x.1‖ ^ 2 = ∑ i : Fin N, ‖x.1 i‖ ^ 2 := by
      simpa using PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) x.1
    rw [hsum, Finset.sum_congr rfl fun i _ ↦ by rw [x.2 i 0], Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hx0_not_K : x.1 0 ∉ K := by
    intro hmem; apply hx
    have hle : ‖x.1 0‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hKR hmem
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt N * R) ^ 2 := by
      rw [hnorm_eq, mul_pow, Real.sq_sqrt hN_pos.le]
      exact mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg (x.1 0)]) hN_pos.le
    have hprod : 0 ≤ Real.sqrt N * R :=
      mul_nonneg (Real.sqrt_nonneg N) (le_max_right R₀ 0)
    nlinarith [norm_nonneg x, hprod]
  have heq : maxDispH B lam x.1 + quadSupFun (WithLp.toLp 2 u) x.1 =
      distSqPenalty B lam (x.1 0) + maxDispNegObj u (x.1 0) := by
    have hx_eq : x.1 = WithLp.toLp 2 (fun _ : Fin N ↦ x.1 0) := PiLp.ext fun i ↦ x.2 i 0
    rw [hx_eq, maxDispH_apply, quadSupFun_eq_sup', maxDispNegObj_apply]
  change M ≤ maxDispH B lam x.1 + quadSupFun (WithLp.toLp 2 u) x.1
  rw [heq]
  exact hKsub hx0_not_K

/-- Existence of solutions to the diagonal formulation `\eqref{app_w_2}` for `lam > 2`
(Section 6.3). -/
theorem exists_isMinOn_maxDisp_penalized2 {n N : ℕ} [NeZero N]
    {B : Set (EuclideanSpace ℝ (Fin n))} (hBcmp : IsCompact B) (hBne : B.Nonempty)
    (u : Fin N → EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 2 < lam)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    ∃ xStar ∈ ((prodSubspace V N ⊓ diagSubspace (EuclideanSpace ℝ (Fin n)) N :
        Submodule ℝ _) : Set _),
      IsMinOn (fun x ↦ maxDispH B lam x + quadSupFun (WithLp.toLp 2 u) x)
        ((prodSubspace V N ⊓ diagSubspace (EuclideanSpace ℝ (Fin n)) N : Submodule ℝ _) : Set _)
        xStar := by
  obtain ⟨zStar, hzStar, hmin⟩ := exists_isMinOn_maxDisp_penalized1 hBcmp hBne u hlam V
  exact ⟨WithLp.toLp 2 (fun _ : Fin N ↦ zStar), ⟨fun _ ↦ hzStar, fun _ _ ↦ rfl⟩,
    (isMinOn_maxDisp2_iff_isMinOn_maxDisp1 B lam u V zStar).2 hmin⟩

/-- Explicit orthogonal projection onto `prodSubspace V N` (Section 6.3, citing Bauschke--Combettes
Proposition 29.3): `(P_{V^N}(x))_i = P_V(x_i)`. -/
theorem starProjection_prodSubspace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {V : Submodule ℝ H} [V.HasOrthogonalProjection] {N : ℕ}
    [(prodSubspace V N).HasOrthogonalProjection]
    (x : PiLp 2 (fun _ : Fin N ↦ H)) (i : Fin N) :
    ((prodSubspace V N).starProjection x) i = V.starProjection (x i) := by
  let p : PiLp 2 (fun _ : Fin N ↦ H) := WithLp.toLp 2 fun j : Fin N ↦ V.starProjection (x j)
  have hp_mem : p ∈ prodSubspace V N := fun j ↦ Submodule.starProjection_apply_mem V (x j)
  have hsub_orth : x - p ∈ (prodSubspace V N)ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro y hy
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    exact (Submodule.mem_orthogonal' V _).1 (V.sub_starProjection_mem_orthogonal (x j)) (y j) (hy j)
  have hproj : (prodSubspace V N).starProjection x = p := by
    calc (prodSubspace V N).starProjection x
        = (prodSubspace V N).starProjection (p + (x - p)) := by rw [add_sub_cancel]
      _ = (prodSubspace V N).starProjection p + (prodSubspace V N).starProjection (x - p) :=
          map_add _ _ _
      _ = p + 0 := by
          rw [(prodSubspace V N).starProjection_eq_self_iff.2 hp_mem,
            (prodSubspace V N).starProjection_apply_eq_zero_iff.2 hsub_orth]
      _ = p := add_zero p
  rw [hproj]

/-- Explicit orthogonal projection onto the diagonal subspace `diagSubspace H N` (Section 6.3):
`(P_𝒟(x))_i = N⁻¹ • ∑_j x_j`. -/
theorem starProjection_diagSubspace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N : ℕ} [NeZero N] [(diagSubspace H N).HasOrthogonalProjection]
    (x : PiLp 2 (fun _ : Fin N ↦ H)) (i : Fin N) :
    ((diagSubspace H N).starProjection x) i = ((N : ℝ)⁻¹) • ∑ j : Fin N, x j := by
  let avg : H := ((N : ℝ)⁻¹) • ∑ j : Fin N, x j
  let p : PiLp 2 (fun _ : Fin N ↦ H) := WithLp.toLp 2 fun _ : Fin N ↦ avg
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hp_mem : p ∈ diagSubspace H N := fun _ _ ↦ rfl
  have hsub_orth : x - p ∈ (diagSubspace H N)ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro y hy
    rw [PiLp.inner_apply]
    have hconst : ∑ j : Fin N, ⟪(x - p) j, y j⟫_ℝ = ∑ j : Fin N, ⟪x j - avg, y 0⟫_ℝ :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hy j 0]; rfl
    rw [hconst, ← sum_inner]
    have hsum0 : ∑ j : Fin N, (x j - avg) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ N avg]
      dsimp only [avg]
      rw [smul_smul, mul_inv_cancel₀ hN_ne, one_smul, sub_self]
    rw [hsum0, inner_zero_left]
  have hproj : (diagSubspace H N).starProjection x = p := by
    calc (diagSubspace H N).starProjection x
        = (diagSubspace H N).starProjection (p + (x - p)) := by rw [add_sub_cancel]
      _ = (diagSubspace H N).starProjection p + (diagSubspace H N).starProjection (x - p) :=
          map_add _ _ _
      _ = p + 0 := by
          rw [(diagSubspace H N).starProjection_eq_self_iff.2 hp_mem,
            (diagSubspace H N).starProjection_apply_eq_zero_iff.2 hsub_orth]
      _ = p := add_zero p
  rw [hproj]

end MaxDispersion

/-! ### Part 3: Section 7 — Algorithms 3 and 4 Equivalences and Closed-Ball Objective -/

section AlgorithmsAndBall

/-! #### Algorithm 3 -/

/-- Algorithm 3 (`\label{alg_max_disp_1}`, Section 7): projected variable smoothing iterates
for `\eqref{app_w_1}` on `ker R`. -/
def algMaxDisp1Seq {n m N : ℕ} [NeZero N]
    (R : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (B : Set (EuclideanSpace ℝ (Fin n))) (lam : ℝ)
    (u : Fin N → EuclideanSpace ℝ (Fin n)) (C α : ℝ)
    (x₁ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₁
  | 1 => x₁
  | k + 2 =>
    let xk := algMaxDisp1Seq R B lam u C α x₁ (k + 1)
    let μk := pvsMu C α (k + 1)
    let μkNN := pvsMuNNReal C α (k + 1)
    (LinearMap.ker R).starProjection
      ((1 / (1 + lam * μk)) •
        ((lam * μk) • Optimization.convexProj B xk +
          TauCeti.proximalMap (fun z ↦ (maxDispNegObj u z : EReal)) μkNN xk))

/-- Definitional recursion for `algMaxDisp1Seq`. -/
theorem algMaxDisp1Seq_def {n m N : ℕ} [NeZero N]
    (R : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (B : Set (EuclideanSpace ℝ (Fin n))) (lam : ℝ)
    (u : Fin N → EuclideanSpace ℝ (Fin n)) (C α : ℝ)
    (x₁ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    algMaxDisp1Seq R B lam u C α x₁ k = match k with
      | 0 => x₁
      | 1 => x₁
      | j + 2 =>
        let xj := algMaxDisp1Seq R B lam u C α x₁ (j + 1)
        let μj := pvsMu C α (j + 1)
        let μjNN := pvsMuNNReal C α (j + 1)
        (LinearMap.ker R).starProjection
          ((1 / (1 + lam * μj)) •
            ((lam * μj) • Optimization.convexProj B xj +
              TauCeti.proximalMap (fun z ↦ (maxDispNegObj u z : EReal)) μjNN xj)) := by
  cases k with | zero => rfl | succ j => cases j <;> rfl

/-- Initial iterate at index `0` of `algMaxDisp1Seq`. -/
@[simp]
theorem algMaxDisp1Seq_zero {n m N : ℕ} [NeZero N]
    (R : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (B : Set (EuclideanSpace ℝ (Fin n))) (lam : ℝ)
    (u : Fin N → EuclideanSpace ℝ (Fin n)) (C α : ℝ)
    (x₁ : EuclideanSpace ℝ (Fin n)) :
    algMaxDisp1Seq R B lam u C α x₁ 0 = x₁ := by
  rfl

/-- Initial iterate at index `1` of `algMaxDisp1Seq`. -/
@[simp]
theorem algMaxDisp1Seq_one {n m N : ℕ} [NeZero N]
    (R : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (B : Set (EuclideanSpace ℝ (Fin n))) (lam : ℝ)
    (u : Fin N → EuclideanSpace ℝ (Fin n)) (C α : ℝ)
    (x₁ : EuclideanSpace ℝ (Fin n)) :
    algMaxDisp1Seq R B lam u C α x₁ 1 = x₁ := by
  rfl

/-- Recurrence for `algMaxDisp1Seq` at `k ≥ 1`. -/
theorem algMaxDisp1Seq_succ_of_pos {n m N : ℕ} [NeZero N]
    (R : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (B : Set (EuclideanSpace ℝ (Fin n))) (lam : ℝ)
    (u : Fin N → EuclideanSpace ℝ (Fin n)) (C α : ℝ)
    (x₁ : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : 1 ≤ k) :
    algMaxDisp1Seq R B lam u C α x₁ (k + 1) =
      (LinearMap.ker R).starProjection
        ((1 / (1 + lam * pvsMu C α k)) •
          ((lam * pvsMu C α k) • Optimization.convexProj B (algMaxDisp1Seq R B lam u C α x₁ k) +
            TauCeti.proximalMap (fun z ↦ (maxDispNegObj u z : EReal)) (pvsMuNNReal C α k)
              (algMaxDisp1Seq R B lam u C α x₁ k))) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hk)
  rfl

private lemma pvsGamma_id_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] {lam C α : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k) :
    pvsGamma lam (ContinuousLinearMap.id ℝ E) C α k =
      pvsMu C α k / (1 + lam * pvsMu C α k) := by
  have hμ : 0 < pvsMu C α k := pvsMu_pos hC hk
  rw [pvsGamma_def, pvsLipConst_def, ContinuousLinearMap.norm_id, one_pow]
  field_simp [hμ.ne']; ring

/-- Gradient step identity for Algorithm 3 (Section 7):
`x - γ_k ∇F_k(x) = (1 / (1 + λ μ_k)) (λ μ_k P_B(x) + prox_{μ_k g̃}(x))`. -/
theorem algMaxDisp1_step_eq {n N : ℕ} [NeZero N]
    (B : Set (EuclideanSpace ℝ (Fin n))) {lam : ℝ} (hlam : 0 ≤ lam)
    (u : Fin N → EuclideanSpace ℝ (Fin n))
    {C α : ℝ} (hC : 0 < C) (h4C : 4 * C ≤ 1) (hα : 0 ≤ α)
    {k : ℕ} (hk : 1 ≤ k) (x : EuclideanSpace ℝ (Fin n)) :
    x - pvsGamma lam (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) C α k •
        regGrad (fun z ↦ lam • (z - Optimization.convexProj B z))
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) (maxDispNegObj u)
          (pvsMuNNReal C α k) x =
      (1 / (1 + lam * pvsMu C α k)) •
        ((lam * pvsMu C α k) • Optimization.convexProj B x +
          TauCeti.proximalMap (fun z ↦ (maxDispNegObj u z : EReal)) (pvsMuNNReal C α k) x) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  · have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
      ⟨⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦ by
        have h0 := congrFun (congrArg WithLp.ofLp h) ⟨0, hn⟩; simp at h0⟩⟩
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hμ_pos : 0 < pvsMu C α k := pvsMu_pos hC hk
    have hμ_le_C : pvsMu C α k ≤ C := by
      rw [pvsMu_def]
      have hle := Real.rpow_le_one_of_one_le_of_nonpos hk1 (neg_nonpos.2 hα)
      nlinarith
    have hcoe : (pvsMuNNReal C α k : ℝ) = pvsMu C α k := coe_pvsMuNNReal_of_nonneg hC.le k
    have hρμ : 0 < 1 - 2 * (pvsMuNNReal C α k : ℝ) := by rw [hcoe]; linarith
    have hwcE := NonsmoothOptimization.isErealWeaklyConvex_coe_iff.2
      (isWeaklyConvex_maxDispNegObj u)
    have hlscE := lsc_coe_ereal (continuous_maxDispNegObj u).lowerSemicontinuous
    have hgrad := NonsmoothOptimization.gradient_moreauEnvelope_of_isErealWeaklyConvex
      (TauCeti.isProper_coe _) hlscE hwcE (pvsMuNNReal_pos hC hk) hρμ x
    have hden_pos : 0 < 1 + lam * pvsMu C α k := by positivity
    rw [pvsGamma_id_eq hC hk, regGrad_def, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, hgrad, hcoe]
    set μ := pvsMu C α k
    set pB := Optimization.convexProj B x
    set px := TauCeti.proximalMap (fun z ↦ (maxDispNegObj u z : EReal)) (pvsMuNNReal C α k) x
    have h1 : 1 - μ / (1 + lam * μ) * lam - μ / (1 + lam * μ) * μ⁻¹ = 0 := by
      field_simp [hμ_pos.ne', hden_pos.ne']; ring
    have h2 : μ / (1 + lam * μ) * lam = 1 / (1 + lam * μ) * (lam * μ) := by ring
    have h3 : μ / (1 + lam * μ) * μ⁻¹ = 1 / (1 + lam * μ) := by
      field_simp [hμ_pos.ne', hden_pos.ne']
    calc x - (μ / (1 + lam * μ)) • (lam • (x - pB) + μ⁻¹ • (x - px))
        = (1 - μ / (1 + lam * μ) * lam - μ / (1 + lam * μ) * μ⁻¹) • x +
            (μ / (1 + lam * μ) * lam) • pB + (μ / (1 + lam * μ) * μ⁻¹) • px := by module
      _ = (1 / (1 + lam * μ) * (lam * μ)) • pB + (1 / (1 + lam * μ)) • px := by
          rw [h1, h2, h3, zero_smul, zero_add]
      _ = (1 / (1 + lam * μ)) • ((lam * μ) • pB + px) := by rw [smul_add, smul_smul]

/-- **Equivalence of Algorithm 3 with Algorithm 1 (`pvsSeq`)**
(Section 7): for `lam > 0`, `0 < α`, `0 < C`, and `4 C ≤ 1`, `algMaxDisp1Seq` agrees pointwise
with `pvsSeq` applied to `\eqref{app_w_1}`. -/
theorem algMaxDisp1Seq_eq_pvsSeq {n m N : ℕ} [NeZero N]
    (R : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (B : Set (EuclideanSpace ℝ (Fin n))) {lam : ℝ} (hlam : 0 < lam)
    (u : Fin N → EuclideanSpace ℝ (Fin n))
    {C α : ℝ} (hC : 0 < C) (h4C : 4 * C ≤ 1) (hα : 0 < α)
    (x₁ : EuclideanSpace ℝ (Fin n)) :
    algMaxDisp1Seq R B lam u C α x₁ =
      pvsSeq (LinearMap.ker R) lam (fun z ↦ lam • (z - Optimization.convexProj B z))
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) (maxDispNegObj u) C α x₁ := by
  funext k
  induction k with
  | zero => simp
  | succ j ih =>
    cases j with
    | zero => simp
    | succ r =>
      have hr : 1 ≤ r + 1 := Nat.succ_le_succ (Nat.zero_le r)
      rw [algMaxDisp1Seq_succ_of_pos _ _ _ _ _ _ _ hr,
        pvsSeq_succ_of_pos _ _ _ _ _ _ _ _ hr, ih,
        algMaxDisp1_step_eq B hlam.le u hC h4C hα.le hr]

/-! #### Smoothness of `maxDispH` and Algorithm 4 -/

/-- Gradient `\nabla H(x) = (\lambda (x_0 - P_B(x_0)), 0, \dots, 0)` of `maxDispH B lam`
(Section 7). -/
def maxDispHGrad {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N : ℕ} [NeZero N] (B : Set H) (lam : ℝ) (x : PiLp 2 (fun _ : Fin N ↦ H)) :
    PiLp 2 (fun _ : Fin N ↦ H) :=
  WithLp.toLp 2 fun i : Fin N ↦ if i = 0 then lam • (x 0 - Optimization.convexProj B (x 0)) else 0

/-- Definitional unfolding of `maxDispHGrad`. -/
theorem maxDispHGrad_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N : ℕ} [NeZero N] (B : Set H) (lam : ℝ) :
    maxDispHGrad (N := N) B lam = fun x ↦
      WithLp.toLp 2 fun i : Fin N ↦
        if i = 0 then lam • (x 0 - Optimization.convexProj B (x 0)) else 0 := by
  rfl

/-- Coordinate evaluation of `maxDispHGrad`. -/
@[simp]
theorem maxDispHGrad_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N : ℕ} [NeZero N] (B : Set H) (lam : ℝ)
    (x : PiLp 2 (fun _ : Fin N ↦ H)) (i : Fin N) :
    maxDispHGrad B lam x i =
      if i = 0 then lam • (x 0 - Optimization.convexProj B (x 0)) else 0 := by
  rfl

/-- Gradient formula for `maxDispH` (Section 7):
`∇H(x) = (λ (x_0 - P_B(x_0)), 0, …, 0)`. -/
theorem hasGradientAt_maxDispH {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {N : ℕ} [NeZero N] {B : Set H}
    (hBne : B.Nonempty) (hBcl : IsClosed B) (hBcvx : Convex ℝ B) (lam : ℝ)
    (x : PiLp 2 (fun _ : Fin N ↦ H)) :
    HasGradientAt (maxDispH B lam) (maxDispHGrad B lam x) x := by
  let proj0 : PiLp 2 (fun _ : Fin N ↦ H) →L[ℝ] H :=
    { toLinearMap :=
        { toFun := fun z ↦ z (0 : Fin N)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      cont := PiLp.continuous_apply 2 (fun _ : Fin N ↦ H) 0 }
  have h1 := hasGradientAt_iff_hasFDerivAt.1
    (hasGradientAt_distSqPenalty hBne hBcl hBcvx lam (proj0 x))
  have hcomp : HasFDerivAt (maxDispH B lam)
      (((InnerProductSpace.toDual ℝ H)
        (lam • (x 0 - Optimization.convexProj B (x 0)))).comp proj0) x :=
    h1.comp x proj0.hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  have hlin :
      (((InnerProductSpace.toDual ℝ H)
          (lam • (x 0 - Optimization.convexProj B (x 0)))).comp proj0) =
        (InnerProductSpace.toDual ℝ (PiLp 2 (fun _ : Fin N ↦ H))) (maxDispHGrad B lam x) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
    rw [PiLp.inner_apply, Finset.sum_eq_single (0 : Fin N)]
    · simp only [maxDispHGrad_apply, ↓reduceIte]; rfl
    · intro i _ hi; simp [maxDispHGrad_apply, hi]
    · intro h0; exact absurd (Finset.mem_univ (0 : Fin N)) h0
  rwa [hlin] at hcomp

/-- Lipschitz smoothness of `maxDispH` (Section 7): `∇H` is `lam`-Lipschitz. -/
theorem hasLipschitzGrad_maxDispH {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {N : ℕ} [NeZero N] {B : Set H}
    (hBne : B.Nonempty) (hBcl : IsClosed B) (hBcvx : Convex ℝ B)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    TauCeti.HasLipschitzGrad lam (maxDispH (N := N) B lam) (maxDispHGrad (N := N) B lam) := by
  refine ⟨hlam, fun x ↦ hasGradientAt_iff_hasFDerivAt.1
    (hasGradientAt_maxDispH hBne hBcl hBcvx lam x), fun x y ↦ ?_⟩
  have hsq : ‖maxDispHGrad B lam x - maxDispHGrad B lam y‖ ^ 2 =
      ‖lam • (x 0 - Optimization.convexProj B (x 0)) -
        lam • (y 0 - Optimization.convexProj B (y 0))‖ ^ 2 := by
    have hsum : ‖maxDispHGrad B lam x - maxDispHGrad B lam y‖ ^ 2 =
        ∑ i : Fin N, ‖(maxDispHGrad B lam x - maxDispHGrad B lam y) i‖ ^ 2 := by
      simpa using PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin N ↦ H)
        (maxDispHGrad B lam x - maxDispHGrad B lam y)
    rw [hsum, Finset.sum_eq_single (0 : Fin N)]
    · simp [PiLp.sub_apply, maxDispHGrad_apply]
    · intro i _ hi; simp [PiLp.sub_apply, maxDispHGrad_apply, hi]
    · intro h0; exact absurd (Finset.mem_univ (0 : Fin N)) h0
  have hnorm_eq : ‖maxDispHGrad B lam x - maxDispHGrad B lam y‖ =
      ‖lam • (x 0 - Optimization.convexProj B (x 0)) -
        lam • (y 0 - Optimization.convexProj B (y 0))‖ := by
    nlinarith [hsq, norm_nonneg (maxDispHGrad B lam x - maxDispHGrad B lam y),
      norm_nonneg (lam • (x 0 - Optimization.convexProj B (x 0)) -
        lam • (y 0 - Optimization.convexProj B (y 0)))]
  rw [hnorm_eq]
  have hlip := (hasLipschitzGrad_distSqPenalty hBne hBcl hBcvx hlam).2.2 (x 0) (y 0)
  have hcoord : ‖x 0 - y 0‖ ≤ ‖x - y‖ := by
    simpa [PiLp.sub_apply] using PiLp.norm_apply_le (x - y) (0 : Fin N)
  exact hlip.trans (mul_le_mul_of_nonneg_left hcoord hlam)

/-- Algorithm 4 (`\label{alg_max_disp_2}`, Section 7): projected variable smoothing iterates
for `\eqref{app_w_2}` on `(ker R)^N ∩ 𝒟`. -/
def algMaxDisp2Seq {n m N : ℕ} [NeZero N]
    (R : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (B : Set (EuclideanSpace ℝ (Fin n))) (lam : ℝ)
    (u : Fin N → EuclideanSpace ℝ (Fin n)) (C α : ℝ)
    (x₁ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))) :
    ℕ → PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))
  | 0 => x₁
  | 1 => x₁
  | k + 2 =>
    let V : Submodule ℝ (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))) :=
      prodSubspace (LinearMap.ker R) N ⊓ diagSubspace (EuclideanSpace ℝ (Fin n)) N
    let xk := algMaxDisp2Seq R B lam u C α x₁ (k + 1)
    let μk := pvsMu C α (k + 1)
    let μkNN := pvsMuNNReal C α (k + 1)
    let zk := maxDispHGrad B lam xk
    V.starProjection
      ((1 / (1 + lam * μk)) •
        (μk • (lam • xk - zk) +
          TauCeti.proximalMap (fun z ↦ (quadSupFun (WithLp.toLp 2 u) z : EReal)) μkNN xk))

/-- Definitional recursion for `algMaxDisp2Seq`. -/
theorem algMaxDisp2Seq_def {n m N : ℕ} [NeZero N]
    (R : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (B : Set (EuclideanSpace ℝ (Fin n))) (lam : ℝ)
    (u : Fin N → EuclideanSpace ℝ (Fin n)) (C α : ℝ)
    (x₁ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    algMaxDisp2Seq R B lam u C α x₁ k = match k with
      | 0 => x₁
      | 1 => x₁
      | j + 2 =>
        let V : Submodule ℝ (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))) :=
          prodSubspace (LinearMap.ker R) N ⊓ diagSubspace (EuclideanSpace ℝ (Fin n)) N
        let xj := algMaxDisp2Seq R B lam u C α x₁ (j + 1)
        let μj := pvsMu C α (j + 1)
        let μjNN := pvsMuNNReal C α (j + 1)
        let zj := maxDispHGrad B lam xj
        V.starProjection
          ((1 / (1 + lam * μj)) •
            (μj • (lam • xj - zj) +
              TauCeti.proximalMap (fun z ↦ (quadSupFun (WithLp.toLp 2 u) z : EReal))
                μjNN xj)) := by
  cases k with | zero => rfl | succ j => cases j <;> rfl

/-- Initial iterate at index `0` of `algMaxDisp2Seq`. -/
@[simp]
theorem algMaxDisp2Seq_zero {n m N : ℕ} [NeZero N]
    (R : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (B : Set (EuclideanSpace ℝ (Fin n))) (lam : ℝ)
    (u : Fin N → EuclideanSpace ℝ (Fin n)) (C α : ℝ)
    (x₁ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))) :
    algMaxDisp2Seq R B lam u C α x₁ 0 = x₁ := by
  rfl

/-- Initial iterate at index `1` of `algMaxDisp2Seq`. -/
@[simp]
theorem algMaxDisp2Seq_one {n m N : ℕ} [NeZero N]
    (R : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (B : Set (EuclideanSpace ℝ (Fin n))) (lam : ℝ)
    (u : Fin N → EuclideanSpace ℝ (Fin n)) (C α : ℝ)
    (x₁ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))) :
    algMaxDisp2Seq R B lam u C α x₁ 1 = x₁ := by
  rfl

/-- Recurrence for `algMaxDisp2Seq` at `k ≥ 1`. -/
theorem algMaxDisp2Seq_succ_of_pos {n m N : ℕ} [NeZero N]
    (R : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (B : Set (EuclideanSpace ℝ (Fin n))) (lam : ℝ)
    (u : Fin N → EuclideanSpace ℝ (Fin n)) (C α : ℝ)
    (x₁ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))) {k : ℕ} (hk : 1 ≤ k) :
    algMaxDisp2Seq R B lam u C α x₁ (k + 1) =
      (prodSubspace (LinearMap.ker R) N ⊓
          diagSubspace (EuclideanSpace ℝ (Fin n)) N).starProjection
        ((1 / (1 + lam * pvsMu C α k)) •
          (pvsMu C α k •
              (lam • algMaxDisp2Seq R B lam u C α x₁ k -
                maxDispHGrad B lam (algMaxDisp2Seq R B lam u C α x₁ k)) +
            TauCeti.proximalMap (fun z ↦ (quadSupFun (WithLp.toLp 2 u) z : EReal))
              (pvsMuNNReal C α k) (algMaxDisp2Seq R B lam u C α x₁ k))) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hk)
  rfl

/-- Gradient step identity for Algorithm 4 (Section 7):
`x - γ_k ∇F_k(x) = (1 / (1 + λ μ_k)) (μ_k (λ x - ∇H(x)) + prox_{μ_k g}(x))`. -/
theorem algMaxDisp2_step_eq {n N : ℕ} [NeZero N]
    (B : Set (EuclideanSpace ℝ (Fin n))) {lam : ℝ} (hlam : 0 ≤ lam)
    (u : Fin N → EuclideanSpace ℝ (Fin n))
    {C α : ℝ} (hC : 0 < C) (h4C : 4 * C ≤ 1) (hα : 0 ≤ α)
    {k : ℕ} (hk : 1 ≤ k) (x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))) :
    x - pvsGamma lam
          (ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)))) C α k •
        regGrad (maxDispHGrad B lam)
          (ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))))
          (quadSupFun (WithLp.toLp 2 u)) (pvsMuNNReal C α k) x =
      (1 / (1 + lam * pvsMu C α k)) •
        (pvsMu C α k • (lam • x - maxDispHGrad B lam x) +
          TauCeti.proximalMap (fun z ↦ (quadSupFun (WithLp.toLp 2 u) z : EReal))
            (pvsMuNNReal C α k) x) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  · have : Nontrivial (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))) :=
      ⟨⟨0, WithLp.toLp 2 fun _ ↦ EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦ by
        have h0 := congrFun (congrArg WithLp.ofLp (congrFun (congrArg WithLp.ofLp h) 0)) ⟨0, hn⟩
        simp at h0⟩⟩
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hμ_pos : 0 < pvsMu C α k := pvsMu_pos hC hk
    have hμ_le_C : pvsMu C α k ≤ C := by
      rw [pvsMu_def]
      have hle := Real.rpow_le_one_of_one_le_of_nonpos hk1 (neg_nonpos.2 hα)
      nlinarith
    have hcoe : (pvsMuNNReal C α k : ℝ) = pvsMu C α k := coe_pvsMuNNReal_of_nonneg hC.le k
    have hρμ : 0 < 1 - 2 * (pvsMuNNReal C α k : ℝ) := by rw [hcoe]; linarith
    have hwcE := NonsmoothOptimization.isErealWeaklyConvex_coe_iff.2
      (isWeaklyConvex_quadSupFun (WithLp.toLp 2 u))
    have hlscE := lsc_coe_ereal (lowerSemicontinuous_quadSupFun (WithLp.toLp 2 u))
    have hgrad := NonsmoothOptimization.gradient_moreauEnvelope_of_isErealWeaklyConvex
      (TauCeti.isProper_coe _) hlscE hwcE (pvsMuNNReal_pos hC hk) hρμ x
    have hden_pos : 0 < 1 + lam * pvsMu C α k := by positivity
    rw [pvsGamma_id_eq hC hk, regGrad_def, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, hgrad, hcoe]
    set μ := pvsMu C α k
    set z := maxDispHGrad B lam x
    set px := TauCeti.proximalMap (fun w ↦ (quadSupFun (WithLp.toLp 2 u) w : EReal))
      (pvsMuNNReal C α k) x
    have h1 : 1 - μ / (1 + lam * μ) * μ⁻¹ = 1 / (1 + lam * μ) * (μ * lam) := by
      field_simp [hμ_pos.ne', hden_pos.ne']; ring
    have h2 : μ / (1 + lam * μ) = 1 / (1 + lam * μ) * μ := by ring
    have h3 : μ / (1 + lam * μ) * μ⁻¹ = 1 / (1 + lam * μ) := by
      field_simp [hμ_pos.ne', hden_pos.ne']
    calc x - (μ / (1 + lam * μ)) • (z + μ⁻¹ • (x - px))
        = (1 - μ / (1 + lam * μ) * μ⁻¹) • x - (μ / (1 + lam * μ)) • z +
            (μ / (1 + lam * μ) * μ⁻¹) • px := by module
      _ = (1 / (1 + lam * μ) * (μ * lam)) • x - (1 / (1 + lam * μ) * μ) • z +
            (1 / (1 + lam * μ)) • px := by rw [h1, h3, h2]
      _ = (1 / (1 + lam * μ)) • (μ • (lam • x - z) + px) := by module

/-- **Equivalence of Algorithm 4 with Algorithm 1 (`pvsSeq`)**
(Section 7): for `lam > 0`, `0 < α`, `0 < C`, and `4 C ≤ 1`, `algMaxDisp2Seq` agrees pointwise
with `pvsSeq` applied to `\eqref{app_w_2}`. -/
theorem algMaxDisp2Seq_eq_pvsSeq {n m N : ℕ} [NeZero N]
    (R : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (B : Set (EuclideanSpace ℝ (Fin n))) {lam : ℝ} (hlam : 0 < lam)
    (u : Fin N → EuclideanSpace ℝ (Fin n))
    {C α : ℝ} (hC : 0 < C) (h4C : 4 * C ≤ 1) (hα : 0 < α)
    (x₁ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))) :
    algMaxDisp2Seq R B lam u C α x₁ =
      pvsSeq (prodSubspace (LinearMap.ker R) N ⊓ diagSubspace (EuclideanSpace ℝ (Fin n)) N)
        lam (maxDispHGrad B lam)
        (ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))))
        (quadSupFun (WithLp.toLp 2 u)) C α x₁ := by
  funext k
  induction k with
  | zero => simp
  | succ j ih =>
    cases j with
    | zero => simp
    | succ r =>
      have hr : 1 ≤ r + 1 := Nat.succ_le_succ (Nat.zero_le r)
      rw [algMaxDisp2Seq_succ_of_pos _ _ _ _ _ _ _ hr,
        pvsSeq_succ_of_pos _ _ _ _ _ _ _ _ hr, ih,
        algMaxDisp2_step_eq B hlam.le u hC h4C hα.le hr]

/-! #### Closed-Ball Distance and Objective Formula -/

/-- Exact distance to a closed ball centered at `0` (Section 7): for `r > 0`,
`d(x, closedBall 0 r) = max (‖x‖ - r) 0`. -/
theorem infDist_closedBall_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {r : ℝ} (hr : 0 < r) (x : H) :
    Metric.infDist x (Metric.closedBall (0 : H) r) = max (‖x‖ - r) 0 := by
  by_cases hx : ‖x‖ ≤ r
  · have hmem : x ∈ Metric.closedBall (0 : H) r := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx
    rw [Metric.infDist_zero_of_mem hmem, max_eq_right (sub_nonpos.2 hx)]
  · push Not at hx
    have hx_pos : 0 < ‖x‖ := lt_trans hr hx
    rw [max_eq_left (sub_nonneg.2 hx.le)]
    refine le_antisymm ?_ ?_
    · let y : H := (r / ‖x‖) • x
      have hy_mem : y ∈ Metric.closedBall (0 : H) r := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ hx_pos.ne']
      have hdist : dist x y = ‖x‖ - r := by
        rw [dist_eq_norm]
        have hsub : x - y = (1 - r / ‖x‖) • x := by dsimp only [y]; rw [sub_smul, one_smul]
        have hcoeff_nn : 0 ≤ 1 - r / ‖x‖ := by rw [sub_nonneg, div_le_one hx_pos]; exact hx.le
        rw [hsub, norm_smul, Real.norm_of_nonneg hcoeff_nn, sub_mul, one_mul,
          div_mul_cancel₀ _ hx_pos.ne']
      exact (Metric.infDist_le_dist_of_mem hy_mem).trans_eq hdist
    · refine (Metric.le_infDist ⟨0, by simp [hr.le]⟩).2 fun y hy ↦ ?_
      have hy_le : ‖y‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
      rw [dist_eq_norm]; linarith [norm_sub_norm_le x y]

/-- Closed-ball objective formula `F_λ` from Section 7: for `B = closedBall 0 r` (`r > 0`),
`distSqPenalty B lam x + maxDispNegObj u x = (lam / 2) * (max (‖x‖ - r) 0)² + max_i (-‖x - u_i‖²)`.
-/
theorem maxDisp_closedBall_obj_eq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {N : ℕ} [NeZero N] {r : ℝ} (hr : 0 < r) (lam : ℝ) (u : Fin N → H) (x : H) :
    distSqPenalty (Metric.closedBall (0 : H) r) lam x + maxDispNegObj u x =
      (lam / 2) * (max (‖x‖ - r) 0) ^ 2 +
        Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N ↦ -‖x - u i‖ ^ 2) := by
  rw [distSqPenalty_apply, infDist_closedBall_zero hr x, maxDispNegObj_apply]

end AlgorithmsAndBall

end

end

end Papers.arxiv_2502_00525
