module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janis Keck, "Frequentist Asymptotics of
   Variational Laplace", arXiv:2507.17697, https://arxiv.org/abs/2507.17697. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_17697.ExponentialFamilyVL
public import Papers.arxiv_2507_17697.GeneralVariationalLaplace

import PaperLib.Statistics.Asymptotic.MEstimator
import Mathlib.Topology.Instances.Matrix

/-!
# Proposition `prop4` in Natural Exponential Families

This module formalizes Proposition `prop4` in natural exponential families from Section
`sec:expfam` (`thesis.tex`, L2046–2136) of Janis Keck,
*Frequentist Asymptotics of Variational Laplace* (`arXiv:2507.17697`), establishing block-wise
positive definiteness, scaled block-Hessian trace convergence, uniform convergence of the scaled
modified Variational Laplace energy on compact slices, and the limiting uniqueness theorem
`prop4_expFam`.

## Main declarations

* `Papers.arxiv_2507_17697.posDef_expFamBlockCovMatrix`,
  `Papers.arxiv_2507_17697.posDef_neg_expFamBlockJointHess`: positive definiteness of diagonal
  block Fisher matrices and negative block joint Hessians for `1 ≤ n`.
* `Papers.arxiv_2507_17697.expFamBlockJointHess_inv_mul_eq_scaled`: scaling invariance of
  `(H_k(μ))⁻¹ * H_k(θ)` under `1 ≤ n`.
* `Papers.arxiv_2507_17697.expFam_block_trace_uniform_tendsto`,
  `Papers.arxiv_2507_17697.expFam_inv_nat_block_trace_uniform_tendsto`: uniform convergence of
  the block trace correction terms on compact slices (Eqs. L2062, L2097, L2111).
* `Papers.arxiv_2507_17697.expFam_modifiedEnergy_uniform_tendsto`,
  `Papers.arxiv_2507_17697.prop4_expFam`: uniform energy convergence (Eqs. L2088, L2105–2114)
  and Proposition `prop4` in natural exponential families (L2046–2136).

## Source correspondence

From `thesis.tex` (`arXiv:2507.17697`), Section `sec:expfam`:

* L2046–2136: `prop4` in exponential families (`expFam_block_trace_uniform_tendsto`,
  `expFam_modifiedEnergy_uniform_tendsto`, `prop4_expFam`).

## Formalization Notes

None (in L2097 `thesis.tex` writes `+` instead of `-` before `n⁻¹ H_π`, whereas L2058–2061 and
`GeneralVariationalLaplace.lean` use `S_k = -H_k⁻¹` with `H_k = -n Cov^k + H_π^k`; both give
the identical limiting behavior).
-/

public section

open Filter InformationTheory Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2507_17697

section Prop4ExpFam

private noncomputable def blockJoinCLM {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J]
    (block : ι → J) :
    ((k : J) → EuclideanSpace ℝ {a : ι // block a = k}) →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := blockJoin block
      map_add' := fun x y ↦ by ext a; simp [blockJoin_apply]
      map_smul' := fun c x ↦ by ext a; simp [blockJoin_apply] }

private lemma continuous_blockJoin {ι J : Type*} (block : ι → J) :
    Continuous (blockJoin block) := by
  rw [show blockJoin block = fun θ ↦ WithLp.toLp 2 fun a ↦ θ (block a) ⟨a, rfl⟩ from
    funext (blockJoin_def block)]
  exact (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp (continuous_pi fun a ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) (⟨a, rfl⟩ : {x : ι // block x = block a})).continuous).comp
      (continuous_apply (block a)))

private lemma continuous_blockSliceUpdate {ι J : Type*} [DecidableEq J] (block : ι → J) (j : J) :
    Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ {a : ι // block a = j} ↦
      blockJoin block (Function.update (blockSplit block p.1) j p.2)) := by
  simp_rw [blockJoin_def]
  refine (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp (continuous_pi fun a ↦ ?_)
  by_cases h : block a = j
  · have heq : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ {x : ι // block x = j} ↦
        Function.update (blockSplit block p.1) j p.2 (block a) ⟨a, rfl⟩) =
        fun p ↦ p.2 ⟨a, h⟩ := by
      ext p; subst h; simp
    rw [heq]; exact (EuclideanSpace.proj (𝕜 := ℝ)
      (⟨a, h⟩ : {x : ι // block x = j})).continuous.comp continuous_snd
  · have heq : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ {x : ι // block x = j} ↦
        Function.update (blockSplit block p.1) j p.2 (block a) ⟨a, rfl⟩) = fun p ↦ p.1 a := by
      ext p; simp [Function.update_of_ne h]
    rw [heq]; exact (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp continuous_fst

private lemma norm_blockSliceUpdate_sub_le {ι J : Type*} [Fintype ι] [DecidableEq J]
    (block : ι → J) (j : J) (μ θ' : EuclideanSpace ℝ ι)
    (μ_j : EuclideanSpace ℝ {a : ι // block a = j}) :
    ‖blockJoin block (Function.update (blockSplit block μ) j μ_j) -
      blockJoin block (Function.update (blockSplit block θ') j μ_j)‖ ≤ ‖μ - θ'‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ ↦ ?_)
  simp only [PiLp.sub_apply, blockJoin_apply, Real.norm_eq_abs, sq_abs]
  by_cases h : block a = j
  · subst h; simp only [Function.update_self, sub_self, zero_pow two_ne_zero]; positivity
  · simp only [Function.update_of_ne h, blockSplit_apply, le_refl]

private lemma norm_blockSplit_sub_le {ι J : Type*} [Fintype ι] [DecidableEq J]
    (block : ι → J) (μ θ' : EuclideanSpace ℝ ι) (k : J) :
    ‖blockSplit block μ k - blockSplit block θ' k‖ ≤ ‖μ - θ'‖ := by
  classical
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  have heq :
      ∑ a : {x : ι // block x = k}, ‖(blockSplit block μ k - blockSplit block θ' k) a‖ ^ 2 =
      ∑ a ∈ Finset.univ.image (Subtype.val : {x : ι // block x = k} → ι),
        ‖(μ - θ') a‖ ^ 2 := by
    rw [Finset.sum_image (fun x _ y _ h ↦ Subtype.coe_injective h)]
    simp only [PiLp.sub_apply, blockSplit_apply]
  rw [heq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by positivity

private lemma inv_smul_matrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    {c : ℝ} (hc : c ≠ 0) (A : Matrix κ κ ℝ) (hA : A.det ≠ 0) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA)]

private lemma matrix_neg_inv_eq_inv_neg {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℝ) : -A⁻¹ = (-A)⁻¹ := by
  by_cases hA : A.det = 0
  · have hneg : (-A).det = 0 := by rw [Matrix.det_neg, hA, mul_zero]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ (by rw [hA]; exact not_isUnit_zero),
      Matrix.nonsing_inv_apply_not_isUnit _ (by rw [hneg]; exact not_isUnit_zero), neg_zero]
  · refine (Matrix.inv_eq_right_inv ?_).symm
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA)]

private lemma tendsto_finset_sum_zero {α : Type*} (s : Finset α)
    (f : ℕ → α → ℝ) (hf : ∀ k ∈ s, Tendsto (fun n ↦ f n k) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ k ∈ s, f n k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa only [add_zero] using (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma exists_radius_abs_sub_lt_of_isCompact {E₁ E₂ : Type*}
    [PseudoMetricSpace E₁] [PseudoMetricSpace E₂] {F : E₁ → E₂ → ℝ → ℝ}
    {x₀ : E₁} {K : Set E₂} (hK : IsCompact K)
    (hcont : ∀ y ∈ K, ContinuousAt (fun z : E₁ × E₂ × ℝ ↦ F z.1 z.2.1 z.2.2) (x₀, y, 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : E₁, dist x x₀ < δ → ∀ c : ℝ, |c| < δ →
      ∀ y ∈ K, |F x y c - F x₀ y 0| < ε := by
  classical
  by_cases hne : K.Nonempty
  · choose r hr_pos hr using fun y : K ↦ Metric.continuousAt_iff.mp (hcont y.1 y.2) (ε / 2)
      (half_pos hε)
    obtain ⟨t, ht_sub⟩ := hK.elim_finite_subcover (fun y : K ↦ Metric.ball y.1 (r y))
      (fun _ ↦ Metric.isOpen_ball) fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩,
        Metric.mem_ball_self (hr_pos ⟨y, hy⟩)⟩
    obtain ⟨y₀, hy₀⟩ := hne
    have ht_ne : t.Nonempty := by
      rcases Set.mem_iUnion₂.mp (ht_sub hy₀) with ⟨y, hy, _⟩; exact ⟨y, hy⟩
    refine ⟨t.inf' ht_ne r, (Finset.lt_inf'_iff ht_ne).mpr fun y _ ↦ hr_pos y,
      fun x hx c hc y hy ↦ ?_⟩
    rcases Set.mem_iUnion₂.mp (ht_sub hy) with ⟨z, hz_mem, hz_ball⟩
    have hmin_le : t.inf' ht_ne r ≤ r z := Finset.inf'_le r hz_mem
    have h1 := hr z (show dist ((x, y, c) : E₁ × E₂ × ℝ) (x₀, z.1, (0 : ℝ)) < r z by
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, sub_zero]
      exact max_lt (hx.trans_le hmin_le) (max_lt hz_ball (hc.trans_le hmin_le)))
    have h2 := hr z (show dist ((x₀, y, (0 : ℝ)) : E₁ × E₂ × ℝ) (x₀, z.1, (0 : ℝ)) < r z by
      rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self]
      exact max_lt (hr_pos z) (max_lt hz_ball (hr_pos z)))
    rw [Real.dist_eq] at h1 h2
    exact (abs_sub_le (F x y c) (F x₀ z.1 0) (F x₀ y 0)).trans_lt
      (by linarith [abs_sub_comm (F x₀ y 0) (F x₀ z.1 0)])
  · refine ⟨1, zero_lt_one, fun _ _ _ _ y hy ↦ (hne ⟨y, hy⟩).elim⟩

private lemma exists_bound_abs_of_isCompact {E₁ E₂ : Type*}
    [PseudoMetricSpace E₁] [PseudoMetricSpace E₂] {F : E₁ → E₂ → ℝ → ℝ}
    {x₀ : E₁} {K : Set E₂} (hK : IsCompact K)
    (hcont : ∀ y ∈ K, ContinuousAt (fun z : E₁ × E₂ × ℝ ↦ F z.1 z.2.1 z.2.2) (x₀, y, 0)) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 ≤ M ∧ ∀ x : E₁, dist x x₀ < δ → ∀ c : ℝ, |c| < δ →
      ∀ y ∈ K, |F x y c| ≤ M := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_radius_abs_sub_lt_of_isCompact hK hcont zero_lt_one
  have hcont_y : ContinuousOn (fun y ↦ |F x₀ y 0|) K := fun y hy ↦ by
    have hg : ContinuousAt (fun y' : E₂ ↦ (x₀, y', (0 : ℝ))) y :=
      continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)
    have hF : ContinuousAt (fun y' : E₂ ↦ F x₀ y' 0) y :=
      ContinuousAt.comp (g := fun z : E₁ × E₂ × ℝ ↦ F z.1 z.2.1 z.2.2)
        (f := fun y' : E₂ ↦ (x₀, y', (0 : ℝ))) (hcont y hy) hg
    exact hF.abs.continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := hK.bddAbove_image hcont_y
  refine ⟨δ, max M₀ 0 + 1, hδ_pos, by positivity, fun x hx c hc y hy ↦ ?_⟩
  have h1 := (hδ x hx c hc y hy).le
  have h2 : |F x₀ y 0| ≤ max M₀ 0 := (hM₀ ⟨y, hy, rfl⟩).trans (le_max_left _ _)
  linarith [abs_sub_abs_le_abs_sub (F x y c) (F x₀ y 0)]

private lemma exists_radius_slice_mem_interior {ι J 𝓨 : Type*} [Fintype ι] [DecidableEq J]
    [MeasurableSpace 𝓨] {ν : Measure 𝓨} {T : 𝓨 → EuclideanSpace ℝ ι} (block : ι → J)
    (j : J) {θ' : EuclideanSpace ℝ ι} (hθ' : θ' ∈ interior (expFamNatDomain ν T))
    {K : Set (EuclideanSpace ℝ {a : ι // block a = j})} (hK : IsCompact K)
    (hK_sub : ∀ μ_j ∈ K, blockJoin block (Function.update (blockSplit block θ') j μ_j) ∈
      interior (expFamNatDomain ν T)) :
    ∃ η : ℝ, 0 < η ∧ ∀ μ : EuclideanSpace ℝ ι, ‖μ - θ'‖ < η →
      μ ∈ interior (expFamNatDomain ν T) ∧
      ∀ μ_j ∈ K, blockJoin block (Function.update (blockSplit block μ) j μ_j) ∈
        interior (expFamNatDomain ν T) := by
  classical
  obtain ⟨η₁, hη₁_pos, hη₁_ball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hθ')
  let Φ : EuclideanSpace ℝ ι × EuclideanSpace ℝ {a : ι // block a = j} →
      EuclideanSpace ℝ ι := fun p ↦ blockJoin block (Function.update (blockSplit block p.1) j p.2)
  have hΦ_open : IsOpen (Φ ⁻¹' interior (expFamNatDomain ν T)) :=
    isOpen_interior.preimage (continuous_blockSliceUpdate block j)
  by_cases hne : K.Nonempty
  · choose r hr_pos hr using fun y : K ↦
      Metric.mem_nhds_iff.mp (hΦ_open.mem_nhds
        (show (θ', y.1) ∈ Φ ⁻¹' interior (expFamNatDomain ν T) from hK_sub y.1 y.2))
    obtain ⟨t, ht_sub⟩ := hK.elim_finite_subcover (fun y : K ↦ Metric.ball y.1 (r y))
      (fun _ ↦ Metric.isOpen_ball) fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩,
        Metric.mem_ball_self (hr_pos ⟨y, hy⟩)⟩
    obtain ⟨y₀, hy₀⟩ := hne
    have ht_ne : t.Nonempty := by
      rcases Set.mem_iUnion₂.mp (ht_sub hy₀) with ⟨y, hy, _⟩; exact ⟨y, hy⟩
    refine ⟨min η₁ (t.inf' ht_ne r),
      lt_min hη₁_pos ((Finset.lt_inf'_iff ht_ne).mpr fun y _ ↦ hr_pos y),
      fun μ hμ ↦ ⟨hη₁_ball ?_, fun μ_j hμ_j ↦ ?_⟩⟩
    · rw [Metric.mem_ball, dist_eq_norm]; exact hμ.trans_le (min_le_left _ _)
    · rcases Set.mem_iUnion₂.mp (ht_sub hμ_j) with ⟨z, hz_mem, hz_ball⟩
      exact hr z (show ((μ, μ_j) : EuclideanSpace ℝ ι × EuclideanSpace ℝ {a : ι // block a = j}) ∈
          Metric.ball (θ', z.1) (r z) by
        rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm]
        exact max_lt (hμ.trans_le ((min_le_right _ _).trans (Finset.inf'_le r hz_mem))) hz_ball)
  · refine ⟨η₁, hη₁_pos, fun μ hμ ↦ ⟨hη₁_ball (by simpa [Metric.mem_ball, dist_eq_norm] using hμ),
      fun μ_j hμ_j ↦ (hne ⟨μ_j, hμ_j⟩).elim⟩⟩

/-- Restriction of a positive-definite `expFamCovMatrix` to block `k` is positive definite. -/
theorem posDef_expFamBlockCovMatrix {ι J 𝓨 : Type*} [Fintype ι] [MeasurableSpace 𝓨]
    (block : ι → J) (ν : Measure 𝓨) (T : 𝓨 → EuclideanSpace ℝ ι)
    (k : J) {θ : EuclideanSpace ℝ ι} (hI : (expFamCovMatrix ν T θ).PosDef) :
    (expFamBlockCovMatrix block ν T k θ).PosDef := by
  rw [expFamBlockCovMatrix_def]
  exact hI.submatrix Subtype.coe_injective

/-- For `1 ≤ n`, log-concavity of the prior and positive definiteness of `expFamCovMatrix` ensure
`(-expFamBlockJointHess block ν T priorHess n k θ).PosDef`. -/
theorem posDef_neg_expFamBlockJointHess {ι J 𝓨 : Type*} [Fintype ι] [MeasurableSpace 𝓨]
    (block : ι → J) (ν : Measure 𝓨) (T : 𝓨 → EuclideanSpace ℝ ι)
    (priorHess : (k : J) → EuclideanSpace ℝ ι →
      Matrix {a : ι // block a = k} {a : ι // block a = k} ℝ)
    {n : ℕ} (hn : 1 ≤ n) (k : J) {θ : EuclideanSpace ℝ ι}
    (hI : (expFamCovMatrix ν T θ).PosDef) (hP : (-priorHess k θ).PosSemidef) :
    (-expFamBlockJointHess block ν T priorHess n k θ).PosDef := by
  classical
  have hbk := posDef_expFamBlockCovMatrix block ν T k hI
  have hcov : ((n : ℝ) • expFamBlockCovMatrix block ν T k θ).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
        hbk.isHermitian.eq], fun x hx ↦ ?_⟩
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos (Nat.cast_pos.mpr hn) (hbk.dotProduct_mulVec_pos hx)
  rw [expFamBlockJointHess_def, neg_add, neg_smul, neg_neg]
  exact hcov.add_posSemidef hP

/-- For `1 ≤ n`, `H_k(μ)⁻¹ * H_k(θ)` equals the scaled product
`(Cov^k(μ) - n⁻¹ H_π^k(μ))⁻¹ * (Cov^k(θ) - n⁻¹ H_π^k(θ))`. -/
theorem expFamBlockJointHess_inv_mul_eq_scaled {ι J 𝓨 : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq J] [MeasurableSpace 𝓨] (block : ι → J) (ν : Measure 𝓨)
    (T : 𝓨 → EuclideanSpace ℝ ι)
    (priorHess : (k : J) → EuclideanSpace ℝ ι →
      Matrix {a : ι // block a = k} {a : ι // block a = k} ℝ)
    {n : ℕ} (hn : 1 ≤ n) (k : J) {μ θ : EuclideanSpace ℝ ι}
    (hI : (expFamCovMatrix ν T μ).PosDef) (hP : (-priorHess k μ).PosSemidef) :
    (expFamBlockJointHess block ν T priorHess n k μ)⁻¹ *
        expFamBlockJointHess block ν T priorHess n k θ =
      (expFamBlockCovMatrix block ν T k μ - (n : ℝ)⁻¹ • priorHess k μ)⁻¹ *
        (expFamBlockCovMatrix block ν T k θ - (n : ℝ)⁻¹ • priorHess k θ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpos_scaled : (expFamBlockCovMatrix block ν T k μ - (n : ℝ)⁻¹ • priorHess k μ).PosDef := by
    rw [sub_eq_add_neg, ← smul_neg]
    exact (posDef_expFamBlockCovMatrix block ν T k hI).add_posSemidef
      (hP.smul (inv_nonneg.mpr hn_pos.le))
  have h1 : expFamBlockJointHess block ν T priorHess n k μ =
      -(n : ℝ) • (expFamBlockCovMatrix block ν T k μ - (n : ℝ)⁻¹ • priorHess k μ) := by
    ext a b; simp [expFamBlockJointHess_apply]; field_simp [hn_pos.ne']; ring
  have h2 : expFamBlockJointHess block ν T priorHess n k θ =
      -(n : ℝ) • (expFamBlockCovMatrix block ν T k θ - (n : ℝ)⁻¹ • priorHess k θ) := by
    ext a b; simp [expFamBlockJointHess_apply]; field_simp [hn_pos.ne']; ring
  rw [h1, h2, inv_smul_matrix (neg_ne_zero.mpr hn_pos.ne') _ hpos_scaled.det_pos.ne',
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hn_pos.ne'),
    one_smul]

private lemma blockTrace_eq_scaled {ι J 𝓨 : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq J]
    [MeasurableSpace 𝓨] (block : ι → J) (ν : Measure 𝓨) (T : 𝓨 → EuclideanSpace ℝ ι)
    (priorHess : (k : J) → EuclideanSpace ℝ ι →
      Matrix {a : ι // block a = k} {a : ι // block a = k} ℝ)
    {n : ℕ} (hn : 1 ≤ n) (k : J) {μ θ : EuclideanSpace ℝ ι}
    (hI : (expFamCovMatrix ν T μ).PosDef) (hP : (-priorHess k μ).PosSemidef) :
    ((-(expFamBlockJointHess block ν T priorHess n k μ))⁻¹ *
        expFamBlockJointHess block ν T priorHess n k θ).trace =
      (-((expFamBlockCovMatrix block ν T k μ - (n : ℝ)⁻¹ • priorHess k μ)⁻¹ *
          (expFamBlockCovMatrix block ν T k θ - (n : ℝ)⁻¹ • priorHess k θ))).trace := by
  rw [← matrix_neg_inv_eq_inv_neg, Matrix.neg_mul,
    expFamBlockJointHess_inv_mul_eq_scaled block ν T priorHess hn k hI hP]

private lemma continuousAt_scaled_blockTrace {ι J 𝓨 : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq J] [MeasurableSpace 𝓨] {ν : Measure 𝓨} [NeZero ν] (block : ι → J)
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T)
    {priorHess : (k : J) → EuclideanSpace ℝ ι →
      Matrix {a : ι // block a = k} {a : ι // block a = k} ℝ}
    (hprior_cont : ∀ k, ContinuousOn (priorHess k) (interior (expFamNatDomain ν T)))
    (hI_dom : ∀ θ ∈ interior (expFamNatDomain ν T), (expFamCovMatrix ν T θ).PosDef)
    (j k : J) {θ' : EuclideanSpace ℝ ι} (hθ' : θ' ∈ interior (expFamNatDomain ν T))
    {μ_j : EuclideanSpace ℝ {a : ι // block a = j}}
    (hμ_j : blockJoin block (Function.update (blockSplit block θ') j μ_j) ∈
      interior (expFamNatDomain ν T)) :
    ContinuousAt
      (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ {a : ι // block a = j} × ℝ ↦
        (-((expFamBlockCovMatrix block ν T k z.1 - max 0 z.2.2 • priorHess k z.1)⁻¹ *
            (expFamBlockCovMatrix block ν T k
                (blockJoin block (Function.update (blockSplit block z.1) j z.2.1)) -
              max 0 z.2.2 • priorHess k
                (blockJoin block (Function.update (blockSplit block z.1) j z.2.1))))).trace)
      (θ', μ_j, 0) := by
  let Φ : EuclideanSpace ℝ ι × EuclideanSpace ℝ {a : ι // block a = j} × ℝ →
      EuclideanSpace ℝ ι :=
    fun z ↦ blockJoin block (Function.update (blockSplit block z.1) j z.2.1)
  have hΦ_cont : Continuous Φ :=
    (continuous_blockSliceUpdate block j).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hcov_cont :
      ContinuousOn (expFamBlockCovMatrix block ν T k) (interior (expFamNatDomain ν T)) :=
    continuousOn_pi.mpr fun a ↦ continuousOn_pi.mpr fun b ↦ by
      simp_rw [expFamBlockCovMatrix_apply]
      exact (contDiffOn_expFamCovMatrix_apply hT a.1 b.1).continuousOn
  let fst' : EuclideanSpace ℝ ι × EuclideanSpace ℝ {a : ι // block a = j} × ℝ →
      EuclideanSpace ℝ ι := Prod.fst
  have hfst : ContinuousAt fst' (θ', μ_j, 0) := continuousAt_fst
  have hcov1 : ContinuousAt (fun z ↦ expFamBlockCovMatrix block ν T k (fst' z)) (θ', μ_j, 0) :=
    ContinuousAt.comp (g := expFamBlockCovMatrix block ν T k)
      (hcov_cont.continuousAt (isOpen_interior.mem_nhds hθ')) hfst
  have hP1 : ContinuousAt (fun z ↦ priorHess k (fst' z)) (θ', μ_j, 0) :=
    ContinuousAt.comp (g := priorHess k)
      ((hprior_cont k).continuousAt (isOpen_interior.mem_nhds hθ')) hfst
  have hcov2 : ContinuousAt (fun z ↦ expFamBlockCovMatrix block ν T k (Φ z)) (θ', μ_j, 0) :=
    ContinuousAt.comp (g := expFamBlockCovMatrix block ν T k)
      (hcov_cont.continuousAt (isOpen_interior.mem_nhds hμ_j)) hΦ_cont.continuousAt
  have hP2 : ContinuousAt (fun z ↦ priorHess k (Φ z)) (θ', μ_j, 0) :=
    ContinuousAt.comp (g := priorHess k)
      ((hprior_cont k).continuousAt (isOpen_interior.mem_nhds hμ_j)) hΦ_cont.continuousAt
  have hmax : ContinuousAt (fun z : EuclideanSpace ℝ ι ×
      EuclideanSpace ℝ {a : ι // block a = j} × ℝ ↦ max (0 : ℝ) z.2.2) (θ', μ_j, 0) :=
    continuousAt_const.max (continuousAt_snd.comp continuousAt_snd)
  let A : EuclideanSpace ℝ ι × EuclideanSpace ℝ {a : ι // block a = j} × ℝ →
      Matrix {a : ι // block a = k} {a : ι // block a = k} ℝ :=
    fun z ↦ expFamBlockCovMatrix block ν T k (fst' z) - max (0 : ℝ) z.2.2 • priorHess k (fst' z)
  have hdet_ne : (A (θ', μ_j, 0)).det ≠ 0 := by
    simp only [A, fst', max_self, zero_smul, sub_zero]
    exact (posDef_expFamBlockCovMatrix block ν T k (hI_dom θ' hθ')).det_pos.ne'
  have hinv_cont : ContinuousAt (fun z ↦ (A z)⁻¹) (θ', μ_j, 0) :=
    (continuousAt_matrix_inv (A (θ', μ_j, 0))
      (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet_ne)).comp
      (hcov1.sub (hmax.smul hP1))
  exact continuous_id.matrix_trace.continuousAt.comp
    (hinv_cont.mul (hcov2.sub (hmax.smul hP2))).neg

/-- **Uniform block trace convergence** in natural exponential families (Eqs. L2062, L2097). -/
theorem expFam_block_trace_uniform_tendsto {ι J Ω 𝓨 : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq J] [MeasurableSpace Ω] [MeasurableSpace 𝓨] {ν : Measure 𝓨}
    [NeZero ν] {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) (block : ι → J)
    (priorHess : (k : J) → EuclideanSpace ℝ ι →
      Matrix {a : ι // block a = k} {a : ι // block a = k} ℝ)
    (hprior_cont : ∀ k, ContinuousOn (priorHess k) (interior (expFamNatDomain ν T)))
    (hprior_conc : ∀ k, ∀ θ ∈ interior (expFamNatDomain ν T), (-priorHess k θ).PosSemidef)
    {θ' : EuclideanSpace ℝ ι} (hθ' : θ' ∈ interior (expFamNatDomain ν T))
    (hI₀ : (expFamCovMatrix ν T θ').PosDef)
    {P_obs : Measure Ω} [IsFiniteMeasure P_obs] {μ : ℕ → Ω → EuclideanSpace ℝ ι}
    (hμ_conv : IsLittleOP P_obs (fun n ω ↦ μ n ω - θ')) (j k : J)
    {K : Set (EuclideanSpace ℝ {a : ι // block a = j})} (hK : IsCompact K)
    (hK_sub : ∀ μ_j ∈ K, blockJoin block (Function.update (blockSplit block θ') j μ_j) ∈
      interior (expFamNatDomain ν T)) :
    ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦ P_obs.real
      {ω | ∃ μ_j ∈ K, δ ≤
        |((-(expFamBlockJointHess block ν T priorHess n k (μ n ω)))⁻¹ *
            expFamBlockJointHess block ν T priorHess n k
              (blockJoin block (Function.update (blockSplit block (μ n ω)) j μ_j))).trace -
          (-((expFamBlockCovMatrix block ν T k θ')⁻¹ *
              expFamBlockCovMatrix block ν T k
                (blockJoin block (Function.update (blockSplit block θ') j μ_j)))).trace|})
      atTop (𝓝 0) := by
  have hI_dom : ∀ θ ∈ interior (expFamNatDomain ν T), (expFamCovMatrix ν T θ).PosDef :=
    fun θ hθ ↦ posDef_expFamCovMatrix_of_posDef hT hθ' hθ hI₀
  let F : EuclideanSpace ℝ ι → EuclideanSpace ℝ {a : ι // block a = j} → ℝ → ℝ :=
    fun x μ_j c ↦ (-((expFamBlockCovMatrix block ν T k x - max 0 c • priorHess k x)⁻¹ *
      (expFamBlockCovMatrix block ν T k
          (blockJoin block (Function.update (blockSplit block x) j μ_j)) -
        max 0 c • priorHess k
          (blockJoin block (Function.update (blockSplit block x) j μ_j))))).trace
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := exists_radius_slice_mem_interior block j hθ' hK hK_sub
  intro δ hδ
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := exists_radius_abs_sub_lt_of_isCompact (F := F) hK
    (fun μ_j hμ_j ↦ continuousAt_scaled_blockTrace block hT hprior_cont hI_dom j k hθ'
      (hK_sub μ_j hμ_j)) hδ
  let η : ℝ := min η₀ η₁
  have hη_pos : 0 < η := lt_min hη₀_pos hη₁_pos
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ (n : ℝ)⁻¹ < η₁ :=
    (eventually_ge_atTop 1).and
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).eventually
        (gt_mem_nhds hη₁_pos))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (hμ_conv η hη_pos)
  filter_upwards [hev] with n ⟨hn1, hn_inv⟩
  refine measureReal_mono fun ω ⟨μ_j, hμ_j, hδ_le⟩ ↦ ?_
  by_contra hlt
  have hnorm : ‖μ n ω - θ'‖ < η := not_le.mp hlt
  have hmem := hη₀ (μ n ω) (hnorm.trans_le (min_le_left _ _))
  have hscaled := blockTrace_eq_scaled block ν T priorHess hn1 k (θ := blockJoin block
    (Function.update (blockSplit block (μ n ω)) j μ_j)) (hI_dom _ hmem.1) (hprior_conc k _ hmem.1)
  have hF_eq : (-((expFamBlockCovMatrix block ν T k (μ n ω) - (n : ℝ)⁻¹ • priorHess k (μ n ω))⁻¹ *
      (expFamBlockCovMatrix block ν T k
          (blockJoin block (Function.update (blockSplit block (μ n ω)) j μ_j)) -
        (n : ℝ)⁻¹ • priorHess k
          (blockJoin block (Function.update (blockSplit block (μ n ω)) j μ_j))))).trace =
      F (μ n ω) μ_j (n : ℝ)⁻¹ := by
    simp [F]
  have hF0_eq : (-((expFamBlockCovMatrix block ν T k θ')⁻¹ *
      expFamBlockCovMatrix block ν T k
        (blockJoin block (Function.update (blockSplit block θ') j μ_j)))).trace = F θ' μ_j 0 := by
    simp [F]
  rw [hscaled, hF_eq, hF0_eq] at hδ_le
  have hlt' := hη₁ (μ n ω) (by simpa [dist_eq_norm] using hnorm.trans_le (min_le_right _ _))
    (n : ℝ)⁻¹ (by rwa [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n))]) μ_j hμ_j
  linarith

/-- Uniform convergence to `0` of `(n : ℝ)⁻¹ * S_k(μ_j)` on compact slices `K` (Eq. L2111). -/
theorem expFam_inv_nat_block_trace_uniform_tendsto {ι J Ω 𝓨 : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq J] [MeasurableSpace Ω] [MeasurableSpace 𝓨] {ν : Measure 𝓨}
    [NeZero ν] {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) (block : ι → J)
    (priorHess : (k : J) → EuclideanSpace ℝ ι →
      Matrix {a : ι // block a = k} {a : ι // block a = k} ℝ)
    (hprior_cont : ∀ k, ContinuousOn (priorHess k) (interior (expFamNatDomain ν T)))
    (hprior_conc : ∀ k, ∀ θ ∈ interior (expFamNatDomain ν T), (-priorHess k θ).PosSemidef)
    {θ' : EuclideanSpace ℝ ι} (hθ' : θ' ∈ interior (expFamNatDomain ν T))
    (hI₀ : (expFamCovMatrix ν T θ').PosDef)
    {P_obs : Measure Ω} [IsFiniteMeasure P_obs] {μ : ℕ → Ω → EuclideanSpace ℝ ι}
    (hμ_conv : IsLittleOP P_obs (fun n ω ↦ μ n ω - θ')) (j k : J)
    {K : Set (EuclideanSpace ℝ {a : ι // block a = j})} (hK : IsCompact K)
    (hK_sub : ∀ μ_j ∈ K, blockJoin block (Function.update (blockSplit block θ') j μ_j) ∈
      interior (expFamNatDomain ν T)) :
    ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦ P_obs.real
      {ω | ∃ μ_j ∈ K, δ ≤ |(n : ℝ)⁻¹ *
        ((-(expFamBlockJointHess block ν T priorHess n k (μ n ω)))⁻¹ *
            expFamBlockJointHess block ν T priorHess n k
              (blockJoin block (Function.update (blockSplit block (μ n ω)) j μ_j))).trace|})
      atTop (𝓝 0) := by
  have hI_dom : ∀ θ ∈ interior (expFamNatDomain ν T), (expFamCovMatrix ν T θ).PosDef :=
    fun θ hθ ↦ posDef_expFamCovMatrix_of_posDef hT hθ' hθ hI₀
  let G : EuclideanSpace ℝ ι × EuclideanSpace ℝ {a : ι // block a = j} × ℝ → ℝ := fun z ↦
    (-((expFamBlockCovMatrix block ν T k z.1 - max 0 z.2.2 • priorHess k z.1)⁻¹ *
      (expFamBlockCovMatrix block ν T k
          (blockJoin block (Function.update (blockSplit block z.1) j z.2.1)) -
        max 0 z.2.2 • priorHess k
          (blockJoin block (Function.update (blockSplit block z.1) j z.2.1))))).trace
  let S_lim : EuclideanSpace ℝ {a : ι // block a = j} → ℝ := fun μ_j ↦
    (-((expFamBlockCovMatrix block ν T k θ')⁻¹ * expFamBlockCovMatrix block ν T k
      (blockJoin block (Function.update (blockSplit block θ') j μ_j)))).trace
  have hS_eq (μ_j : EuclideanSpace ℝ {a : ι // block a = j}) : S_lim μ_j = G (θ', μ_j, 0) := by
    simp [S_lim, G]
  have hS_cont : ContinuousOn (fun μ_j ↦ |S_lim μ_j|) K := fun μ_j hμ_j ↦ by
    have hg : ContinuousAt (fun y' : EuclideanSpace ℝ {a : ι // block a = j} ↦
        (θ', y', (0 : ℝ))) μ_j :=
      continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)
    have hG_at : ContinuousAt (fun y' : EuclideanSpace ℝ {a : ι // block a = j} ↦
        G (θ', y', (0 : ℝ))) μ_j :=
      ContinuousAt.comp (g := G) (f := fun y' : EuclideanSpace ℝ {a : ι // block a = j} ↦
        (θ', y', (0 : ℝ)))
        (continuousAt_scaled_blockTrace block hT hprior_cont hI_dom j k hθ' (hK_sub μ_j hμ_j)) hg
    have hc : ContinuousAt (fun y' ↦ |S_lim y'|) μ_j := by
      simp_rw [hS_eq]; exact hG_at.abs
    exact hc.continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := hK.bddAbove_image hS_cont
  let M : ℝ := max M₀ 0 + 1
  intro δ hδ
  have hev_M : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * M < δ := by
    have ht := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const M
    rw [zero_mul] at ht; exact ht.eventually (gt_mem_nhds hδ)
  have ht1 :=
    expFam_block_trace_uniform_tendsto hT block priorHess hprior_cont hprior_conc hθ' hI₀
      hμ_conv j k hK hK_sub 1 zero_lt_one
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ ht1
  filter_upwards [hev_M] with n hnM
  refine measureReal_mono fun ω ⟨μ_j, hμ_j, hδ_le⟩ ↦ ⟨μ_j, hμ_j, ?_⟩
  by_contra! hlt
  have hlim : |S_lim μ_j| ≤ max M₀ 0 := (hM₀ ⟨μ_j, hμ_j, rfl⟩).trans (le_max_left _ _)
  have hbd : |((-(expFamBlockJointHess block ν T priorHess n k (μ n ω)))⁻¹ *
      expFamBlockJointHess block ν T priorHess n k
        (blockJoin block (Function.update (blockSplit block (μ n ω)) j μ_j))).trace| ≤ M := by
    linarith [abs_sub_abs_le_abs_sub
      (((-(expFamBlockJointHess block ν T priorHess n k (μ n ω)))⁻¹ *
        expFamBlockJointHess block ν T priorHess n k
          (blockJoin block (Function.update (blockSplit block (μ n ω)) j μ_j))).trace)
      (S_lim μ_j)]
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n))] at hδ_le
  linarith [mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n))]

private lemma inv_nat_vlModifiedEnergy_sub_eq {ι J Ω 𝓨 : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype J] [DecidableEq J] [MeasurableSpace 𝓨] {ν : Measure 𝓨} [NeZero ν]
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) (block : ι → J)
    (logPrior : EuclideanSpace ℝ ι → ℝ)
    (priorHess : (k : J) → EuclideanSpace ℝ ι →
      Matrix {a : ι // block a = k} {a : ι // block a = k} ℝ)
    {θ₀ θ' : EuclideanSpace ℝ ι} (hθ₀ : θ₀ ∈ interior (expFamNatDomain ν T))
    (Y : ℕ → Ω → 𝓨) (μ : ℕ → Ω → EuclideanSpace ℝ ι) {n : ℕ} (hn1 : 1 ≤ n) (ω : Ω) (j : J)
    (μ_j : EuclideanSpace ℝ {a : ι // block a = j})
    (hΦ_n : blockJoin block (Function.update (blockSplit block (μ n ω)) j μ_j) ∈
      interior (expFamNatDomain ν T))
    (hΦ_0 : blockJoin block (Function.update (blockSplit block θ') j μ_j) ∈
      interior (expFamNatDomain ν T)) :
    let Φ := fun x y ↦ blockJoin block (Function.update (blockSplit block x) j y)
    let Tbar : EuclideanSpace ℝ ι := (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, T (Y i ω)
    (n : ℝ)⁻¹ * vlModifiedEnergy (fun y θ_blk ↦ expFamLogLik ν T y (blockJoin block θ_blk))
        (fun θ_blk ↦ logPrior (blockJoin block θ_blk))
        (fun n _ k θ_blk ↦ expFamBlockJointHess block ν T priorHess n k (blockJoin block θ_blk))
        Y (fun n ω ↦ blockSplit block (μ n ω))
        (fun n ω k ↦ -(expFamBlockJointHess block ν T priorHess n k (μ n ω))⁻¹)
        (blockSplit block θ₀) n ω j μ_j -
      (-(klDiv (expFamMeasure ν T θ₀) (expFamMeasure ν T (Φ θ' μ_j))).toReal) =
      (expFamCumulant ν T (Φ θ' μ_j) - expFamCumulant ν T (Φ (μ n ω) μ_j)) +
      ⟪Φ (μ n ω) μ_j - Φ θ' μ_j, Tbar⟫_ℝ + ⟪Φ θ' μ_j - θ₀, Tbar - expFamMean ν T θ₀⟫_ℝ +
      (n : ℝ)⁻¹ * logPrior (Φ (μ n ω) μ_j) +
      2⁻¹ * ∑ k ∈ Finset.univ.erase j, (n : ℝ)⁻¹ *
        ((-(expFamBlockJointHess block ν T priorHess n k (μ n ω)))⁻¹ *
          expFamBlockJointHess block ν T priorHess n k (Φ (μ n ω) μ_j)).trace := by
  intro Φ Tbar
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsum : ∑ i ∈ Finset.range n,
      (expFamLogLik ν T (Y i ω) (Φ (μ n ω) μ_j) - expFamLogLik ν T (Y i ω) θ₀) =
      ∑ i ∈ Finset.range n, (⟪Φ (μ n ω) μ_j - θ₀, T (Y i ω)⟫_ℝ -
        (expFamCumulant ν T (Φ (μ n ω) μ_j) - expFamCumulant ν T θ₀)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [expFamLogLik_eq_inner_sub_cumulant (interior_subset hΦ_n),
      expFamLogLik_eq_inner_sub_cumulant (interior_subset hθ₀), inner_sub_left]; ring
  have hlik : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      (expFamLogLik ν T (Y i ω) (Φ (μ n ω) μ_j) - expFamLogLik ν T (Y i ω) θ₀) =
      (expFamCumulant ν T θ₀ - expFamCumulant ν T (Φ (μ n ω) μ_j)) +
        ⟪Φ (μ n ω) μ_j - θ₀, Tbar⟫_ℝ := by
    rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← inner_sum, mul_sub, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul,
      ← real_inner_smul_right]; ring
  have hkl : -(klDiv (expFamMeasure ν T θ₀) (expFamMeasure ν T (Φ θ' μ_j))).toReal =
      (expFamCumulant ν T θ₀ - expFamCumulant ν T (Φ θ' μ_j)) +
        ⟪Φ θ' μ_j - θ₀, expFamMean ν T θ₀⟫_ℝ := by
    rw [toReal_klDiv_expFamMeasure_eq_cumulant hT hθ₀ (interior_subset hΦ_0)]; ring
  have htr_eq : (n : ℝ)⁻¹ * (2⁻¹ * ∑ k ∈ Finset.univ.erase j,
      ((-(expFamBlockJointHess block ν T priorHess n k (μ n ω)))⁻¹ *
        expFamBlockJointHess block ν T priorHess n k (Φ (μ n ω) μ_j)).trace) =
      2⁻¹ * ∑ k ∈ Finset.univ.erase j, (n : ℝ)⁻¹ *
        ((-(expFamBlockJointHess block ν T priorHess n k (μ n ω)))⁻¹ *
          expFamBlockJointHess block ν T priorHess n k (Φ (μ n ω) μ_j)).trace := by
    rw [mul_left_comm, Finset.mul_sum]
  rw [vlModifiedEnergy_def, blockJoin_blockSplit, mul_add, mul_add, hlik, hkl]
  dsimp only [Φ, Tbar] at htr_eq ⊢
  simp_rw [matrix_neg_inv_eq_inv_neg]
  rw [htr_eq]
  have hin : ⟪Φ (μ n ω) μ_j - θ₀, Tbar⟫_ℝ - ⟪Φ θ' μ_j - θ₀, expFamMean ν T θ₀⟫_ℝ =
      ⟪Φ (μ n ω) μ_j - Φ θ' μ_j, Tbar⟫_ℝ + ⟪Φ θ' μ_j - θ₀, Tbar - expFamMean ν T θ₀⟫_ℝ := by
    simp only [inner_sub_left, inner_sub_right]; ring
  dsimp only [Φ, Tbar] at hin
  linarith [hin]

/-- **Uniform convergence of the scaled modified Variational Laplace energy** in natural
exponential families (Eqs. L2088, L2105–2114). -/
theorem expFam_modifiedEnergy_uniform_tendsto {ι J Ω 𝓨 : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype J] [DecidableEq J] [MeasurableSpace Ω] [MeasurableSpace 𝓨] {ν : Measure 𝓨}
    [NeZero ν] {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) (block : ι → J)
    (logPrior : EuclideanSpace ℝ ι → ℝ)
    (hlogPrior_cont : ContinuousOn logPrior (interior (expFamNatDomain ν T)))
    (priorHess : (k : J) → EuclideanSpace ℝ ι →
      Matrix {a : ι // block a = k} {a : ι // block a = k} ℝ)
    (hprior_cont : ∀ k, ContinuousOn (priorHess k) (interior (expFamNatDomain ν T)))
    (hprior_conc : ∀ k, ∀ θ ∈ interior (expFamNatDomain ν T), (-priorHess k θ).PosSemidef)
    {θ₀ θ' : EuclideanSpace ℝ ι} (hθ₀ : θ₀ ∈ interior (expFamNatDomain ν T))
    (hθ' : θ' ∈ interior (expFamNatDomain ν T)) (hI₀ : (expFamCovMatrix ν T θ').PosDef)
    {P_obs : Measure Ω} [IsFiniteMeasure P_obs] (Y : ℕ → Ω → 𝓨)
    {μ : ℕ → Ω → EuclideanSpace ℝ ι} (hμ_conv : IsLittleOP P_obs (fun n ω ↦ μ n ω - θ'))
    (hmean_conv : IsLittleOP P_obs (fun n ω ↦
      (n : ℝ)⁻¹ • (∑ i ∈ Finset.range n, T (Y i ω)) - expFamMean ν T θ₀))
    (j : J) {K : Set (EuclideanSpace ℝ {a : ι // block a = j})} (hK : IsCompact K)
    (hK_sub : ∀ μ_j ∈ K, blockJoin block (Function.update (blockSplit block θ') j μ_j) ∈
      interior (expFamNatDomain ν T)) :
    ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦ P_obs.real
      {ω | ∃ μ_j ∈ K, δ ≤ |(n : ℝ)⁻¹ *
        vlModifiedEnergy (fun y θ_blk ↦ expFamLogLik ν T y (blockJoin block θ_blk))
          (fun θ_blk ↦ logPrior (blockJoin block θ_blk))
          (fun n _ k θ_blk ↦ expFamBlockJointHess block ν T priorHess n k (blockJoin block θ_blk))
          Y (fun n ω ↦ blockSplit block (μ n ω))
          (fun n ω k ↦ -(expFamBlockJointHess block ν T priorHess n k (μ n ω))⁻¹)
          (blockSplit block θ₀) n ω j μ_j -
        (-(klDiv (expFamMeasure ν T θ₀) (expFamMeasure ν T
          (blockJoin block (Function.update (blockSplit block θ') j μ_j)))).toReal)|})
      atTop (𝓝 0) := by
  intro δ hδ
  let Φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ {a : ι // block a = j} → EuclideanSpace ℝ ι :=
    fun x μ_j ↦ blockJoin block (Function.update (blockSplit block x) j μ_j)
  have hΦ_cont : Continuous (fun z : EuclideanSpace ℝ ι ×
      EuclideanSpace ℝ {a : ι // block a = j} × ℝ ↦ Φ z.1 z.2.1) :=
    (continuous_blockSliceUpdate block j).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := exists_radius_slice_mem_interior block j hθ' hK hK_sub
  obtain ⟨η_A, hη_A_pos, hη_A⟩ := exists_radius_abs_sub_lt_of_isCompact
    (F := fun x μ_j _ ↦ expFamCumulant ν T (Φ x μ_j)) hK (fun μ_j hμ_j ↦
      ContinuousAt.comp (g := expFamCumulant ν T) ((continuousOn_expFamCumulant hT).continuousAt
        (isOpen_interior.mem_nhds (hK_sub μ_j hμ_j))) hΦ_cont.continuousAt)
    (show (0 : ℝ) < δ / 5 by linarith)
  obtain ⟨η_π, M_π, hη_π_pos, _, hM_π⟩ := exists_bound_abs_of_isCompact
    (F := fun x μ_j _ ↦ logPrior (Φ x μ_j)) hK (fun μ_j hμ_j ↦
      ContinuousAt.comp (g := logPrior) (hlogPrior_cont.continuousAt
        (isOpen_interior.mem_nhds (hK_sub μ_j hμ_j))) hΦ_cont.continuousAt)
  obtain ⟨M_d₀, hM_d₀⟩ := hK.bddAbove_image (f := fun μ_j ↦ ‖Φ θ' μ_j - θ₀‖)
    (((continuous_blockSliceUpdate block j).comp (continuous_const.prodMk continuous_id)).sub
      continuous_const).norm.continuousOn
  let M_d : ℝ := max M_d₀ 0 + 1
  have hMd_pos : 0 < M_d := by positivity
  let R_T : ℝ := ‖expFamMean ν T θ₀‖ + 1
  have hR_T_pos : 0 < R_T := by positivity
  let η : ℝ := min η₀ (min η_A (min η_π (δ / (5 * R_T))))
  have hη_pos : 0 < η := lt_min hη₀_pos (lt_min hη_A_pos (lt_min hη_π_pos (by positivity)))
  let η_T : ℝ := min 1 (δ / (5 * M_d))
  have hη_T_pos : 0 < η_T := lt_min zero_lt_one (by positivity)
  let N_card : ℕ := (Finset.univ.erase j).card
  let δ_tr : ℝ := (δ / 5) / ((N_card : ℝ) + 1)
  have htr_tend : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.univ.erase j, P_obs.real
      {ω | ∃ μ_j ∈ K, δ_tr ≤ |(n : ℝ)⁻¹ * ((-(expFamBlockJointHess block ν T priorHess n k
        (μ n ω)))⁻¹ * expFamBlockJointHess block ν T priorHess n k (Φ (μ n ω) μ_j)).trace|})
      atTop (𝓝 0) :=
    tendsto_finset_sum_zero (Finset.univ.erase j) _ fun k _ ↦
      expFam_inv_nat_block_trace_uniform_tendsto hT block priorHess hprior_cont hprior_conc
        hθ' hI₀ hμ_conv j k hK hK_sub δ_tr (by positivity)
  have hev_π : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * M_π < δ / 5 := by
    have ht := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const M_π
    rw [zero_mul] at ht; exact ht.eventually (gt_mem_nhds (by linarith))
  let errEvt (n : ℕ) : Set Ω := {ω | η ≤ ‖μ n ω - θ'‖} ∪
    {ω | η_T ≤ ‖(n : ℝ)⁻¹ • (∑ i ∈ Finset.range n, T (Y i ω)) - expFamMean ν T θ₀‖} ∪
    ⋃ k ∈ Finset.univ.erase j, {ω | ∃ μ_j ∈ K, δ_tr ≤ |(n : ℝ)⁻¹ *
      ((-(expFamBlockJointHess block ν T priorHess n k (μ n ω)))⁻¹ *
        expFamBlockJointHess block ν T priorHess n k (Φ (μ n ω) μ_j)).trace|}
  have herr_tend : Tendsto (fun n : ℕ ↦ P_obs.real (errEvt n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ (measureReal_union_le _ _).trans
      (add_le_add (measureReal_union_le _ _) (measureReal_biUnion_finset_le _ _)))
      (by simpa using ((hμ_conv η hη_pos).add (hmean_conv η_T hη_T_pos)).add htr_tend)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ herr_tend
  filter_upwards [eventually_ge_atTop 1, hev_π] with n hn1 hnπ
  refine measureReal_mono fun ω ⟨μ_j, hμ_j, hδ_le⟩ ↦ ?_
  by_contra hnot
  simp only [errEvt, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
    not_le] at hnot
  rcases hnot with ⟨⟨hμ_lt, hT_lt⟩, htr_lt⟩
  have hmem := hη₀ (μ n ω) (hμ_lt.trans_le (min_le_left _ _))
  rw [inv_nat_vlModifiedEnergy_sub_eq hT block logPrior priorHess hθ₀ Y μ hn1 ω j μ_j
    (hmem.2 μ_j hμ_j) (hK_sub μ_j hμ_j)] at hδ_le
  set Tbar : EuclideanSpace ℝ ι := (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, T (Y i ω)
  set s1 : ℝ := expFamCumulant ν T (Φ θ' μ_j) - expFamCumulant ν T (Φ (μ n ω) μ_j)
  set s2 : ℝ := ⟪Φ (μ n ω) μ_j - Φ θ' μ_j, Tbar⟫_ℝ
  set s3 : ℝ := ⟪Φ θ' μ_j - θ₀, Tbar - expFamMean ν T θ₀⟫_ℝ
  set s4 : ℝ := (n : ℝ)⁻¹ * logPrior (Φ (μ n ω) μ_j)
  set s5 : ℝ := 2⁻¹ * ∑ k ∈ Finset.univ.erase j, (n : ℝ)⁻¹ *
    ((-(expFamBlockJointHess block ν T priorHess n k (μ n ω)))⁻¹ *
      expFamBlockJointHess block ν T priorHess n k (Φ (μ n ω) μ_j)).trace
  have hTbar_norm : ‖Tbar‖ ≤ R_T := by
    have htri := norm_sub_le (Tbar - expFamMean ν T θ₀) (-expFamMean ν T θ₀)
    simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at htri
    linarith [hT_lt.trans_le (min_le_left _ _)]
  have hdist_A : dist (μ n ω) θ' < η_A := by
    rw [dist_eq_norm]; exact hμ_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hdist_π : dist (μ n ω) θ' < η_π := by
    rw [dist_eq_norm]
    exact hμ_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h1 : |s1| < δ / 5 := by
    rw [show |s1| = |expFamCumulant ν T (Φ (μ n ω) μ_j) - expFamCumulant ν T (Φ θ' μ_j)| from
      abs_sub_comm _ _]
    exact hη_A (μ n ω) hdist_A 0 (by simp [hη_A_pos]) μ_j hμ_j
  have h2 : |s2| < δ / 5 := by
    calc |s2| ≤ ‖Φ (μ n ω) μ_j - Φ θ' μ_j‖ * ‖Tbar‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖μ n ω - θ'‖ * R_T := mul_le_mul (norm_blockSliceUpdate_sub_le block j (μ n ω) θ' μ_j)
          hTbar_norm (norm_nonneg _) (norm_nonneg _)
      _ < (δ / (5 * R_T)) * R_T := mul_lt_mul_of_pos_right (hμ_lt.trans_le
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))) hR_T_pos
      _ = δ / 5 := by field_simp [hR_T_pos.ne']
  have h3 : |s3| < δ / 5 := by
    have hle_Md : ‖Φ θ' μ_j - θ₀‖ ≤ M_d :=
      ((hM_d₀ ⟨μ_j, hμ_j, rfl⟩).trans (le_max_left _ _)).trans (by linarith)
    calc |s3| ≤ ‖Φ θ' μ_j - θ₀‖ * ‖Tbar - expFamMean ν T θ₀‖ := abs_real_inner_le_norm _ _
      _ ≤ M_d * ‖Tbar - expFamMean ν T θ₀‖ := mul_le_mul_of_nonneg_right hle_Md (norm_nonneg _)
      _ < M_d * (δ / (5 * M_d)) :=
          mul_lt_mul_of_pos_left (hT_lt.trans_le (min_le_right _ _)) hMd_pos
      _ = δ / 5 := by field_simp [hMd_pos.ne']
  have h4 : |s4| < δ / 5 := by
    rw [show s4 = (n : ℝ)⁻¹ * logPrior (Φ (μ n ω) μ_j) from rfl, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n))]
    exact (mul_le_mul_of_nonneg_left (hM_π (μ n ω) hdist_π 0 (by simp [hη_π_pos]) μ_j hμ_j)
      (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n))).trans_lt hnπ
  have h5 : |s5| < δ / 5 := by
    rw [show s5 = 2⁻¹ * ∑ k ∈ Finset.univ.erase j, _ from rfl, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹)]
    have hsum_le : |∑ k ∈ Finset.univ.erase j, (n : ℝ)⁻¹ *
        ((-(expFamBlockJointHess block ν T priorHess n k (μ n ω)))⁻¹ *
          expFamBlockJointHess block ν T priorHess n k (Φ (μ n ω) μ_j)).trace| ≤
        (N_card : ℝ) * δ_tr := (Finset.abs_sum_le_sum_abs _ _).trans <| by
      rw [show (N_card : ℝ) * δ_tr = ∑ _k ∈ Finset.univ.erase j, δ_tr by
        simp [N_card, nsmul_eq_mul]]
      exact Finset.sum_le_sum fun k hk ↦ (not_le.mp (not_and.mp (htr_lt k hk μ_j) hμ_j)).le
    have hN : (N_card : ℝ) * δ_tr < δ / 5 := by
      calc (N_card : ℝ) * ((δ / 5) / ((N_card : ℝ) + 1)) =
          (δ / 5) * ((N_card : ℝ) / ((N_card : ℝ) + 1)) := by ring
        _ < (δ / 5) * 1 := by gcongr; rw [div_lt_one (by positivity)]; linarith
        _ = δ / 5 := mul_one _
    linarith
  have htri : |s1 + s2 + s3 + s4 + s5| ≤ |s1| + |s2| + |s3| + |s4| + |s5| := by
    linarith [abs_add_le (s1 + s2 + s3 + s4) s5, abs_add_le (s1 + s2 + s3) s4,
      abs_add_le (s1 + s2) s3, abs_add_le s1 s2]
  linarith

/-- **Proposition `prop4` in natural exponential families** (L2046–2136): combining
`expFam_modifiedEnergy_uniform_tendsto` with `prop4_varlap_limit_eq_true` and strict convexity of
KL divergence, any consistent limit `θ'` of Variational Laplace coordinatewise maximizers equals
the true natural parameter `θ₀`. -/
theorem prop4_expFam {ι J Ω 𝓨 : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    [MeasurableSpace Ω] [MeasurableSpace 𝓨] {ν : Measure 𝓨} [NeZero ν]
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) (block : ι → J)
    (logPrior : EuclideanSpace ℝ ι → ℝ)
    (hlogPrior_cont : ContinuousOn logPrior (interior (expFamNatDomain ν T)))
    (priorHess : (k : J) → EuclideanSpace ℝ ι →
      Matrix {a : ι // block a = k} {a : ι // block a = k} ℝ)
    (hprior_cont : ∀ k, ContinuousOn (priorHess k) (interior (expFamNatDomain ν T)))
    (hprior_conc : ∀ k, ∀ θ ∈ interior (expFamNatDomain ν T), (-priorHess k θ).PosSemidef)
    {θ₀ θ' : EuclideanSpace ℝ ι} (hθ₀ : θ₀ ∈ interior (expFamNatDomain ν T))
    (hθ' : θ' ∈ interior (expFamNatDomain ν T))
    (hident : ∀ θ ∈ interior (expFamNatDomain ν T), θ ≠ θ₀ →
      expFamMeasure ν T θ ≠ expFamMeasure ν T θ₀)
    {P_obs : Measure Ω} [IsProbabilityMeasure P_obs] (Y : ℕ → Ω → 𝓨)
    {μ : ℕ → Ω → EuclideanSpace ℝ ι} (hμ_conv : IsLittleOP P_obs (fun n ω ↦ μ n ω - θ'))
    (hmean_conv : IsLittleOP P_obs (fun n ω ↦
      (n : ℝ)⁻¹ • (∑ i ∈ Finset.range n, T (Y i ω)) - expFamMean ν T θ₀))
    (hmax_slice : ∀ j : J, ∃ μ_star : EuclideanSpace ℝ {a : ι // block a = j},
      blockJoin block (Function.update (blockSplit block θ') j μ_star) ∈
        interior (expFamNatDomain ν T) ∧
      IsMaxOn (fun μ_j ↦ -(klDiv (expFamMeasure ν T θ₀) (expFamMeasure ν T
        (blockJoin block (Function.update (blockSplit block θ') j μ_j)))).toReal)
        {μ_j | blockJoin block (Function.update (blockSplit block θ') j μ_j) ∈
          interior (expFamNatDomain ν T)} μ_star)
    (hμ_max : ∀ (n : ℕ) ω (j : J) (μ_j : EuclideanSpace ℝ {a : ι // block a = j}),
      blockJoin block (Function.update (blockSplit block (μ n ω)) j μ_j) ∈
        interior (expFamNatDomain ν T) →
      vlModifiedEnergy (fun y θ_blk ↦ expFamLogLik ν T y (blockJoin block θ_blk))
        (fun θ_blk ↦ logPrior (blockJoin block θ_blk))
        (fun n _ k θ_blk ↦ expFamBlockJointHess block ν T priorHess n k (blockJoin block θ_blk))
        Y (fun n ω ↦ blockSplit block (μ n ω))
        (fun n ω k ↦ -(expFamBlockJointHess block ν T priorHess n k (μ n ω))⁻¹)
        (blockSplit block θ₀) n ω j μ_j ≤
      vlModifiedEnergy (fun y θ_blk ↦ expFamLogLik ν T y (blockJoin block θ_blk))
        (fun θ_blk ↦ logPrior (blockJoin block θ_blk))
        (fun n _ k θ_blk ↦ expFamBlockJointHess block ν T priorHess n k (blockJoin block θ_blk))
        Y (fun n ω ↦ blockSplit block (μ n ω))
        (fun n ω k ↦ -(expFamBlockJointHess block ν T priorHess n k (μ n ω))⁻¹)
        (blockSplit block θ₀) n ω j (blockSplit block (μ n ω) j)) :
    θ' = θ₀ := by
  classical
  have _ := isProbabilityMeasure_expFamMeasure (interior_subset hθ₀)
  have hI_dom0 := posDef_expFamCovMatrix_of_identifiable hT isOpen_interior hθ₀ Subset.rfl hident
  have hI_θ' := posDef_expFamCovMatrix_of_posDef hT hθ₀ hθ' hI_dom0
  obtain ⟨hstrict_conv, hstrict_strict⟩ :=
    strictConvexOn_toReal_klDiv_expFamMeasure hT hθ₀ hI_dom0
  let P_model : ((k : J) → EuclideanSpace ℝ {a : ι // block a = k}) → Measure 𝓨 := fun θ_blk ↦
    if blockJoin block θ_blk ∈ expFamNatDomain ν T then expFamMeasure ν T (blockJoin block θ_blk)
    else expFamMeasure ν T θ₀
  have _ : ∀ θ_blk, IsProbabilityMeasure (P_model θ_blk) := fun θ_blk ↦ by
    dsimp [P_model]; split_ifs with h
    · exact isProbabilityMeasure_expFamMeasure h
    · exact isProbabilityMeasure_expFamMeasure (interior_subset hθ₀)
  let S_blk : Set ((k : J) → EuclideanSpace ℝ {a : ι // block a = k}) :=
    {θ_blk | blockJoin block θ_blk ∈ interior (expFamNatDomain ν T)}
  have hS_open : IsOpen S_blk := isOpen_interior.preimage (continuous_blockJoin block)
  have hP_eq : ∀ θ_blk ∈ S_blk, P_model θ_blk = expFamMeasure ν T (blockJoin block θ_blk) :=
    fun θ_blk h ↦ ite_eq_left_iff.mpr fun hnot ↦ (hnot (interior_subset h)).elim
  have hθ₀_blk : blockSplit block θ₀ ∈ S_blk := by simpa [S_blk] using hθ₀
  have hθ'_blk : blockSplit block θ' ∈ S_blk := by simpa [S_blk] using hθ'
  have hident_blk : ∀ θ_blk ∈ S_blk, θ_blk ≠ blockSplit block θ₀ →
      P_model θ_blk ≠ P_model (blockSplit block θ₀) := fun θ_blk hθ hne ↦ by
    rw [hP_eq θ_blk hθ, hP_eq _ hθ₀_blk, blockJoin_blockSplit]
    exact hident _ hθ fun heq ↦
      hne (by simpa [blockSplit_blockJoin] using congrArg (blockSplit block) heq)
  have hfin_blk : ∀ θ_blk ∈ S_blk, klDiv (P_model (blockSplit block θ₀)) (P_model θ_blk) ≠ ⊤ :=
    fun θ_blk hθ ↦ by
      rw [hP_eq _ hθ₀_blk, hP_eq θ_blk hθ, blockJoin_blockSplit]
      exact klDiv_expFamMeasure_ne_top hT hθ₀ (interior_subset hθ)
  have hKL_conv_blk : ConvexOn ℝ S_blk
      (fun θ_blk ↦ (klDiv (P_model (blockSplit block θ₀)) (P_model θ_blk)).toReal) := by
    refine ((convexOn_toReal_klDiv_expFamMeasure hT hθ₀).comp_linearMap
      (blockJoinCLM block).toLinearMap).congr fun θ_blk hθ ↦ ?_
    simp only [Function.comp_def, ContinuousLinearMap.coe_coe, blockJoinCLM]
    rw [hP_eq _ hθ₀_blk, hP_eq θ_blk hθ, blockJoin_blockSplit]; rfl
  have hKL_diff_blk : DifferentiableAt ℝ
      (fun θ_blk ↦ (klDiv (P_model (blockSplit block θ₀)) (P_model θ_blk)).toReal)
      (blockSplit block θ') := by
    have hθ'_pt : blockJoinCLM block (blockSplit block θ') = θ' := by
      simp [blockJoinCLM]
    have hd0 : HasFDerivAt
        (fun τ ↦ (klDiv (expFamMeasure ν T θ₀) (expFamMeasure ν T τ)).toReal)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι))
          (expFamMean ν T θ' - expFamMean ν T θ₀))
        (blockJoinCLM block (blockSplit block θ')) := by
      rw [hθ'_pt]
      exact (hasGradientAt_toReal_klDiv_expFamMeasure hT hθ₀ hθ').hasFDerivAt
    have hd := hd0.comp (blockSplit block θ') (blockJoinCLM block).hasFDerivAt
    have hev : (fun θ_blk ↦ (klDiv (P_model (blockSplit block θ₀)) (P_model θ_blk)).toReal) =ᶠ[
        𝓝 (blockSplit block θ')]
        (fun τ ↦ (klDiv (expFamMeasure ν T θ₀) (expFamMeasure ν T τ)).toReal) ∘
          blockJoinCLM block := by
      filter_upwards [hS_open.mem_nhds hθ'_blk] with θ_blk hθ
      simp only [Function.comp_def]
      rw [hP_eq _ hθ₀_blk, hP_eq θ_blk hθ, blockJoin_blockSplit]; rfl
    exact (hd.congr_of_eventuallyEq hev).differentiableAt
  have hμ_conv_blk :
      IsLittleOP P_obs (fun n ω ↦ blockSplit block (μ n ω) - blockSplit block θ') :=
    isLittleOP_of_norm_le hμ_conv (Eventually.of_forall fun n ω ↦
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k ↦ norm_blockSplit_sub_le block _ _ k)
  have hslice_blk : ∀ j : J, ∃ μ_star : EuclideanSpace ℝ {a : ι // block a = j},
      IsMaxOn (fun μ_j ↦ -(klDiv (P_model (blockSplit block θ₀))
        (P_model (Function.update (blockSplit block θ') j μ_j))).toReal)
        {μ_j | Function.update (blockSplit block θ') j μ_j ∈ S_blk} μ_star ∧
      IsLittleOP P_obs (fun n ω ↦ blockSplit block (μ n ω) j - μ_star) := by
    intro j; obtain ⟨μ_star, hμ_star_mem, hμ_star_max⟩ := hmax_slice j
    refine ⟨μ_star, fun μ_j hμ_j ↦ ?_, ?_⟩
    · change -(klDiv (P_model (blockSplit block θ₀))
          (P_model (Function.update (blockSplit block θ') j μ_j))).toReal ≤
        -(klDiv (P_model (blockSplit block θ₀))
          (P_model (Function.update (blockSplit block θ') j μ_star))).toReal
      rw [hP_eq _ hθ₀_blk, hP_eq (Function.update (blockSplit block θ') j μ_j) hμ_j,
        hP_eq (Function.update (blockSplit block θ') j μ_star) hμ_star_mem, blockJoin_blockSplit]
      exact hμ_star_max hμ_j
    · let Φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ {a : ι // block a = j} →
          EuclideanSpace ℝ ι := fun x μ_j ↦
        blockJoin block (Function.update (blockSplit block x) j μ_j)
      let M_j : EuclideanSpace ℝ {a : ι // block a = j} → ℝ := fun μ_j ↦
        -(klDiv (expFamMeasure ν T θ₀) (expFamMeasure ν T (Φ θ' μ_j))).toReal
      let slice : Set (EuclideanSpace ℝ {a : ι // block a = j}) :=
        {μ_j | Φ θ' μ_j ∈ interior (expFamNatDomain ν T)}
      have hΦ_cont_slice : Continuous (Φ θ') :=
        (continuous_blockSliceUpdate block j).comp (continuous_const.prodMk continuous_id)
      have hslice_open : IsOpen slice := isOpen_interior.preimage hΦ_cont_slice
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (hslice_open.mem_nhds
        (x := blockSplit block θ' j)
        (by simpa [slice, Φ, Function.update_eq_self, blockJoin_blockSplit] using hθ'))
      have hr_cball : Metric.closedBall (blockSplit block θ' j) (r / 2) ⊆ slice :=
        (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_ball
      let K : Set (EuclideanSpace ℝ {a : ι // block a = j}) :=
        Metric.closedBall (blockSplit block θ' j) (r / 2) ∪ {μ_star}
      have hK_compact : IsCompact K := (isCompact_closedBall _ _).union isCompact_singleton
      have hK_sub : ∀ μ_j ∈ K, Φ θ' μ_j ∈ interior (expFamNatDomain ν T) := by
        rintro μ_j (hball | hpt)
        · exact hr_cball hball
        · rw [Set.mem_singleton_iff.mp hpt]; exact hμ_star_mem
      have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
      have hM_cont : Continuous (fun μ_j : K ↦ M_j μ_j.1) := continuous_iff_continuousAt.mpr
        fun ⟨μ_j, hμ_j⟩ ↦ by
          dsimp only [M_j]
          have hg := (hasGradientAt_toReal_klDiv_expFamMeasure hT hθ₀
            (hK_sub μ_j hμ_j)).continuousAt
          have hf : ContinuousAt (fun x : K ↦ Φ θ' x.1) ⟨μ_j, hμ_j⟩ :=
            (hΦ_cont_slice.comp continuous_subtype_val).continuousAt
          exact (hg.comp (f := fun x : K ↦ Φ θ' x.1) hf).neg
      have hM_uniq : ∀ μ_j : K, μ_j ≠ ⟨μ_star, Set.mem_union_right _ rfl⟩ →
          M_j μ_j.1 < M_j μ_star := fun ⟨μ_j, hμ_j⟩ hne ↦ by
        refine lt_of_le_of_ne (hμ_star_max (hK_sub μ_j hμ_j)) fun heq ↦ ?_
        have hPhi_ne : Φ θ' μ_j ≠ Φ θ' μ_star := fun hPhi ↦ hne <| Subtype.ext <| by
          simpa [Φ] using congrArg (fun u ↦ blockSplit block u j) hPhi
        have hmid_mem : (2⁻¹ : ℝ) • Φ θ' μ_j + (2⁻¹ : ℝ) • Φ θ' μ_star =
            Φ θ' ((2⁻¹ : ℝ) • μ_j + (2⁻¹ : ℝ) • μ_star) := by
          ext a; by_cases h : block a = j
          · subst h; simp [Φ]
          · simp [Φ, Function.update_of_ne h]; ring
        have hlt_kl := hstrict_strict (hK_sub μ_j hμ_j) hμ_star_mem hPhi_ne
          (a := (2⁻¹ : ℝ)) (b := (2⁻¹ : ℝ)) (by positivity) (by positivity) (by norm_num)
        rw [hmid_mem] at hlt_kl
        have hmid_int : Φ θ' ((2⁻¹ : ℝ) • μ_j + (2⁻¹ : ℝ) • μ_star) ∈
            interior (expFamNatDomain ν T) := by
          rw [← hmid_mem]
          exact hstrict_conv (hK_sub μ_j hμ_j) hμ_star_mem
            (by positivity) (by positivity) (by norm_num)
        have hle_mid := hμ_star_max hmid_int
        dsimp [M_j] at heq hlt_kl hle_mid; linarith
      have hsep := isWellSeparatedMaximizer_of_compact hM_cont.upperSemicontinuous hM_uniq
      obtain ⟨η_star, hη_star_pos, hη_star⟩ := Metric.mem_nhds_iff.mp
        ((isOpen_interior.preimage ((continuous_blockSliceUpdate block j).comp
          (continuous_id.prodMk continuous_const))).mem_nhds hμ_star_mem)
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := (isWellSeparatedMaximizer_iff.mp hsep) ε hε
      have hev_unif := expFam_modifiedEnergy_uniform_tendsto hT block logPrior hlogPrior_cont
        priorHess hprior_cont hprior_conc hθ₀ hθ' hI_θ' Y hμ_conv hmean_conv j hK_compact hK_sub
        (δ / 3) (by positivity)
      let η_m : ℝ := min (r / 2) η_star
      have herr_tend : Tendsto (fun n : ℕ ↦ P_obs.real {ω | η_m ≤ ‖μ n ω - θ'‖} + P_obs.real
          {ω | ∃ μ_j ∈ K, δ / 3 ≤ |(n : ℝ)⁻¹ * vlModifiedEnergy
            (fun y θ_blk ↦ expFamLogLik ν T y (blockJoin block θ_blk))
            (fun θ_blk ↦ logPrior (blockJoin block θ_blk))
            (fun n _ k θ_blk ↦ expFamBlockJointHess block ν T priorHess n k
              (blockJoin block θ_blk))
            Y (fun n ω ↦ blockSplit block (μ n ω))
            (fun n ω k ↦ -(expFamBlockJointHess block ν T priorHess n k (μ n ω))⁻¹)
            (blockSplit block θ₀) n ω j μ_j - M_j μ_j|}) atTop (𝓝 0) := by
        simpa only [add_zero] using
          (hμ_conv η_m (lt_min (half_pos hr_pos) hη_star_pos)).add hev_unif
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ herr_tend
      filter_upwards [eventually_ge_atTop 1] with n _
      refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_le] at hnot
      rcases hnot with ⟨hnorm_lt, hunif_lt⟩
      have hmem_ball : blockSplit block (μ n ω) j ∈
          Metric.closedBall (blockSplit block θ' j) (r / 2) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact (norm_blockSplit_sub_le block (μ n ω) θ' j).trans
          (hnorm_lt.trans_le (min_le_left _ _)).le
      have hmem_K : blockSplit block (μ n ω) j ∈ K := Set.mem_union_left _ hmem_ball
      have hsep_le := hδ ⟨blockSplit block (μ n ω) j, hmem_K⟩
        (by simpa [Subtype.dist_eq, dist_eq_norm] using hω)
      have hstar_int : Φ (μ n ω) μ_star ∈ interior (expFamNatDomain ν T) :=
        hη_star (by
          simpa [Metric.mem_ball, dist_eq_norm] using hnorm_lt.trans_le (min_le_right _ _))
      have hI_le := mul_le_mul_of_nonneg_left (hμ_max n ω j μ_star hstar_int)
        (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n))
      have hu1 := not_and.mp (hunif_lt μ_star) (Set.mem_union_right _ rfl)
      have hu2 := not_and.mp (hunif_lt (blockSplit block (μ n ω) j)) hmem_K
      push Not at hu1 hu2
      linarith [(abs_lt.mp hu1).1, (abs_lt.mp hu2).2, hI_le, hsep_le]
  have heq := prop4_varlap_limit_eq_true hS_open hθ₀_blk hθ'_blk hident_blk hfin_blk hKL_conv_blk
    hKL_diff_blk hμ_conv_blk hslice_blk
  simpa [blockJoin_blockSplit] using congrArg (blockJoin block) heq

end Prop4ExpFam

end Papers.arxiv_2507_17697
