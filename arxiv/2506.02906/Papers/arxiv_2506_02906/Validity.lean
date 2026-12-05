module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyi Wang, Guanghui Wang, Zhaojun Wang,
   Changliang Zou, "Power Enhancement of Permutation-Augmented Partial-Correlation Tests via
   Fixed-Row Permutations", arXiv:2506.02906 (v1), https://arxiv.org/abs/2506.02906. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02906.Defs

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite-Sample Validity and Collinearity Degeneracy of Fixed-Row Permutation Tests

Formalization of the linear-model invariance and collinearity power degeneracy (Section 1.1),
fixed-row subgroup structure (Section 2.1 and Appendix A.1), orthogonal permutation transferability
(Condition 1), and finite-sample $2\alpha$ Type I error control (Theorem 1 and Appendix A.1) for
fixed-row permutation-augmented partial-correlation tests.

## Main declarations

- `Papers.«arxiv-2506.02906».pairedFStatLeft_add_mulVec`,
  `Papers.«arxiv-2506.02906».pairedFStatRight_add_mulVec`,
  `Papers.«arxiv-2506.02906».pairedFStatLeft_linearModel`,
  `Papers.«arxiv-2506.02906».pairedFStatRight_linearModel`: Nuisance-effect and linear-model
  invariance of the paired F-statistics under $Y = X\beta + Z\theta + \epsilon$.
- `Papers.«arxiv-2506.02906».pairedFStatRight_le_pairedFStatLeft_of_mem`,
  `Papers.«arxiv-2506.02906».conformalPValue_gt_half_of_collinear`,
  `Papers.«arxiv-2506.02906».not_conformalPValue_le_of_collinear`: Collinearity inequality
  $T_{0,i} \le T_{i,0}$, degeneracy $p_{\mathrm{val}} > 1/2$, and non-rejection at any level
  $\alpha \le 1/2$ when $X \in \mathcal{C}(P_{\pi_i} X, Z, P_{\pi_i} Z)$ for all $i$.
- `Papers.«arxiv-2506.02906».fixedRowSubgroupEquiv`,
  `Papers.«arxiv-2506.02906».card_fixedRowSubgroup`,
  `Papers.«arxiv-2506.02906».mem_fixedRowSubgroup_tail_iff`: Isomorphism
  $\mathcal{S}_{n \mid \mathcal{R}} \simeq \mathcal{S}_{[n] \setminus \mathcal{R}}$ and
  cardinality $|\mathcal{S}_{n \mid \mathcal{R}}| = (n - |\mathcal{R}|)!$.
- `Papers.«arxiv-2506.02906».permLinearEquiv`,
  `Papers.«arxiv-2506.02906».permLinearEquiv_apply`,
  `Papers.«arxiv-2506.02906».measurable_permVec`,
  `Papers.«arxiv-2506.02906».pairedFStatKernel_satisfiesTransferability`,
  `Papers.«arxiv-2506.02906».pairedFStat_eq_nullResid_of_permRows_eq`: Orthogonal row-permutation
  linear isometry $v \mapsto P_\pi v$, verification of Condition 1, and null residual reduction
  under $P_\pi Z = Z$.
- `Papers.«arxiv-2506.02906».IsExchangeableNoise`,
  `Papers.«arxiv-2506.02906».isExchangeableNoise_def`,
  `Papers.«arxiv-2506.02906».isExchangeableNoise_iff`,
  `Papers.«arxiv-2506.02906».jointTestLaw`, `Papers.«arxiv-2506.02906».jointTestLaw_def`,
  `Papers.«arxiv-2506.02906».theorem1_validity`,
  `Papers.«arxiv-2506.02906».theorem1_validity_pairedFStat`: Finite-sample $2\alpha$ Type I error
  control (Theorem 1) for general transferable paired statistics and paired F-statistics.

## Source correspondence

- Section 1.1 (`eq:F`, `eq:pval`, line 176): `pairedFStatLeft_add_mulVec`,
  `pairedFStatRight_add_mulVec`, `pairedFStatLeft_linearModel`, `pairedFStatRight_linearModel`,
  `pairedFStatRight_le_pairedFStatLeft_of_mem`, `conformalPValue_gt_half_of_collinear`,
  `not_conformalPValue_le_of_collinear`.
- Section 2.1 (`sec:restrict`) & Appendix A.1: `fixedRowSubgroupEquiv`, `card_fixedRowSubgroup`,
  `mem_fixedRowSubgroup_tail_iff`.
- Section 2.2 (`condition:transfer`, `thm:validity`) & Appendix A.1: `permLinearEquiv`,
  `permLinearEquiv_apply`, `measurable_permVec`, `pairedFStatKernel_satisfiesTransferability`,
  `pairedFStat_eq_nullResid_of_permRows_eq`, `IsExchangeableNoise`, `jointTestLaw`,
  `theorem1_validity`, `theorem1_validity_pairedFStat`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2506_02906

open MeasureTheory ProbabilityTheory
open scoped ENNReal Nat

/-! ### Private Helpers for Column-Space Projections and Rank-Sum Counting -/

private lemma toLp_mulVec_mem_colSpace {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ)
    (θ : Fin p → ℝ) :
    WithLp.toLp 2 (Z.mulVec θ) ∈ colSpace Z := by
  have heq : WithLp.toLp 2 (Z.mulVec θ) = ∑ j : Fin p, θ j • matrixCol Z j := by
    ext i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [heq, colSpace_def]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))

private lemma residNormSq_add_of_mem {n : ℕ} {K : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {y z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ K) :
    residNormSq K (y + z) = residNormSq K y := by
  have hproj : K.starProjection z = z := Submodule.starProjection_eq_self_iff.mpr hz
  have horth : Kᗮ.starProjection z = 0 := by
    simp [Submodule.starProjection_orthogonal, hproj]
  simp [residNormSq_def, residProj_def, map_add, horth]

private lemma colSpace_le_augSpace_middle {n p : ℕ} (X : EuclideanSpace ℝ (Fin n))
    (Z Z' : Matrix (Fin n) (Fin p) ℝ) :
    colSpace Z ≤ augSpace X Z Z' := by
  rw [augSpace_def]
  exact le_sup_right.trans le_sup_left

private lemma colSpace_le_augSpace_right {n p : ℕ} (X : EuclideanSpace ℝ (Fin n))
    (Z Z' : Matrix (Fin n) (Fin p) ℝ) :
    colSpace Z' ≤ augSpace X Z Z' := by
  rw [augSpace_def]
  exact le_sup_right

private noncomputable def halfTieScore {B : ℕ} (M : Fin (B + 1) → Fin (B + 1) → ℝ)
    (k l : Fin (B + 1)) : ℝ :=
  by
    classical
    exact (if M l k < M k l then (1 : ℝ) else 0) +
      (if M k l = M l k then (1 / 2 : ℝ) else 0)

private lemma halfTieScore_nonneg {B : ℕ} (M : Fin (B + 1) → Fin (B + 1) → ℝ)
    (k l : Fin (B + 1)) :
    0 ≤ halfTieScore M k l := by
  classical
  dsimp [halfTieScore]
  split_ifs <;> positivity

private lemma halfTieScore_add_symm {B : ℕ} (M : Fin (B + 1) → Fin (B + 1) → ℝ)
    (k l : Fin (B + 1)) :
    halfTieScore M k l + halfTieScore M l k = 1 := by
  classical
  dsimp [halfTieScore]
  rcases lt_trichotomy (M l k) (M k l) with hlt | heq | hgt
  · simp [hlt, hlt.ne, hlt.ne', not_lt.mpr hlt.le]
  · simp [heq]
    norm_num
  · simp [hgt, hgt.ne, hgt.ne', not_lt.mpr hgt.le]

private lemma halfTieScore_self {B : ℕ} (M : Fin (B + 1) → Fin (B + 1) → ℝ)
    (l : Fin (B + 1)) :
    halfTieScore M l l = 1 / 2 := by
  have h := halfTieScore_add_symm M l l
  linarith

private noncomputable def halfTieRankSum {B : ℕ} (M : Fin (B + 1) → Fin (B + 1) → ℝ)
    (l : Fin (B + 1)) : ℝ :=
  1 / 2 + ∑ k : Fin (B + 1), halfTieScore M k l

private lemma halfTieRankSum_zero_eq {B : ℕ} (M : Fin (B + 1) → Fin (B + 1) → ℝ) :
    halfTieRankSum M 0 =
      ((B : ℝ) + 1) * conformalPValue (fun i ↦ M i.succ 0) (fun i ↦ M 0 i.succ) := by
  classical
  have hpos : (0 : ℝ) < (B : ℝ) + 1 := by positivity
  rw [halfTieRankSum, Fin.sum_univ_succ, halfTieScore_self, conformalPValue_def,
    mul_div_cancel₀ _ hpos.ne']
  dsimp [halfTieScore]
  ring

private lemma card_halfTieRankSum_le_lt {B : ℕ} (M : Fin (B + 1) → Fin (B + 1) → ℝ)
    {α : ℝ} (hα : 0 < α) :
    ((by classical exact (Finset.univ.filter fun l : Fin (B + 1) ↦
        halfTieRankSum M l ≤ α * ((B : ℝ) + 1)).card : ℕ) : ℝ) <
      2 * α * ((B : ℝ) + 1) := by
  classical
  let I := Finset.univ.filter fun l : Fin (B + 1) ↦ halfTieRankSum M l ≤ α * ((B : ℝ) + 1)
  change (I.card : ℝ) < 2 * α * ((B : ℝ) + 1)
  have hBpos : (0 : ℝ) < (B : ℝ) + 1 := by positivity
  rcases I.eq_empty_or_nonempty with hI | hI
  · rw [hI, Finset.card_empty, Nat.cast_zero]
    positivity
  · have hcard_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
    have hupper : ∑ l ∈ I, halfTieRankSum M l ≤ (I.card : ℝ) * (α * ((B : ℝ) + 1)) := by
      calc
        ∑ l ∈ I, halfTieRankSum M l ≤ ∑ _l ∈ I, α * ((B : ℝ) + 1) :=
          Finset.sum_le_sum fun l hl ↦ (Finset.mem_filter.mp hl).2
        _ = (I.card : ℝ) * (α * ((B : ℝ) + 1)) := by simp
    have hpair : 2 * ∑ l ∈ I, ∑ k ∈ I, halfTieScore M k l = (I.card : ℝ) ^ 2 := by
      calc
        2 * ∑ l ∈ I, ∑ k ∈ I, halfTieScore M k l
            = (∑ l ∈ I, ∑ k ∈ I, halfTieScore M k l) +
                (∑ k ∈ I, ∑ l ∈ I, halfTieScore M k l) := by
              rw [Finset.sum_comm]; ring
        _ = ∑ l ∈ I, ∑ k ∈ I, (halfTieScore M k l + halfTieScore M l k) := by
              simp only [← Finset.sum_add_distrib]
        _ = ∑ _l ∈ I, ∑ _k ∈ I, (1 : ℝ) := by
              simp only [halfTieScore_add_symm]
        _ = (I.card : ℝ) ^ 2 := by simp [sq]
    have hlower : (I.card : ℝ) * ((I.card : ℝ) + 1) / 2 ≤ ∑ l ∈ I, halfTieRankSum M l := by
      have hsub : ∑ l ∈ I, ∑ k ∈ I, halfTieScore M k l ≤
          ∑ l ∈ I, ∑ k : Fin (B + 1), halfTieScore M k l := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        exact Finset.sum_le_univ_sum_of_nonneg fun k ↦ halfTieScore_nonneg M k l
      have hsum : ∑ l ∈ I, halfTieRankSum M l =
          (I.card : ℝ) * (1 / 2) + ∑ l ∈ I, ∑ k : Fin (B + 1), halfTieScore M k l := by
        simp [halfTieRankSum, Finset.sum_add_distrib]
      linarith
    have hquad : (I.card : ℝ) * ((I.card : ℝ) + 1) / 2 ≤ (I.card : ℝ) * (α * ((B : ℝ) + 1)) :=
      hlower.trans hupper
    have hlin : ((I.card : ℝ) + 1) / 2 ≤ α * ((B : ℝ) + 1) := by
      nlinarith
    linarith

private def mcSwapSubgroup {n B : ℕ} (R : Finset (Fin n)) (b₀ : Fin B) :
    (Fin B → fixedRowSubgroup R) ≃ (Fin B → fixedRowSubgroup R) where
  toFun π b := if b = b₀ then (π b₀)⁻¹ else π b * (π b₀)⁻¹
  invFun π b := if b = b₀ then (π b₀)⁻¹ else π b * (π b₀)⁻¹
  left_inv π := by
    ext b
    by_cases hb : b = b₀ <;> simp [hb, mul_assoc]
  right_inv π := by
    ext b
    by_cases hb : b = b₀ <;> simp [hb, mul_assoc]

private lemma map_pi_uniformFixedRowLaw_mcSwap {n B : ℕ} (R : Finset (Fin n)) (b₀ : Fin B) :
    (Measure.pi fun _ : Fin B ↦ uniformFixedRowLaw R).map (mcSwapSubgroup R b₀) =
      Measure.pi fun _ : Fin B ↦ uniformFixedRowLaw R := by
  let Q := Measure.pi fun _ : Fin B ↦ uniformFixedRowLaw R
  have hQ_singleton : ∀ π : Fin B → fixedRowSubgroup R,
      Q {π} = ((Fintype.card (fixedRowSubgroup R) : ℝ≥0∞)⁻¹) ^ B := by
    intro π
    have hsing : ({π} : Set (Fin B → fixedRowSubgroup R)) = Set.univ.pi fun b ↦ {π b} := by
      ext f
      simp [funext_iff]
    rw [hsing, Measure.pi_pi]
    simp [uniformFixedRowLaw_def]
  have hpre : ∀ π : Fin B → fixedRowSubgroup R,
      (mcSwapSubgroup R b₀) ⁻¹' {π} = {mcSwapSubgroup R b₀ π} := by
    intro π
    ext f
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h ▸ ((mcSwapSubgroup R b₀).left_inv f).symm,
      fun h ↦ h ▸ (mcSwapSubgroup R b₀).right_inv π⟩
  refine Measure.ext_of_singleton fun π ↦ ?_
  rw [Measure.map_apply .of_discrete (measurableSet_singleton π),
    hpre π, hQ_singleton, hQ_singleton]

public section

/-! ### Linear-Model Invariance and Collinearity Degeneracy (Section 1.1) -/

/-- Left paired F-statistic invariance under adding nuisance covariate effects $Z\theta$:
$T_{i,0}(Y + Z\theta) = T_{i,0}(Y)$. -/
theorem pairedFStatLeft_add_mulVec {n p : ℕ} (π : Equiv.Perm (Fin n))
    (X : EuclideanSpace ℝ (Fin n)) (Z : Matrix (Fin n) (Fin p) ℝ) (θ : Fin p → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    pairedFStatLeft π X Z (y + WithLp.toLp 2 (Z.mulVec θ)) = pairedFStatLeft π X Z y := by
  rw [pairedFStatLeft_def, pairedFStatLeft_def]
  exact residNormSq_add_of_mem
    (colSpace_le_augSpace_middle X Z (permRows π Z) (toLp_mulVec_mem_colSpace Z θ))

/-- Right paired F-statistic invariance under adding nuisance covariate effects $Z\theta$:
$T_{0,i}(Y + Z\theta) = T_{0,i}(Y)$. -/
theorem pairedFStatRight_add_mulVec {n p : ℕ} (π : Equiv.Perm (Fin n))
    (X : EuclideanSpace ℝ (Fin n)) (Z : Matrix (Fin n) (Fin p) ℝ) (θ : Fin p → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    pairedFStatRight π X Z (y + WithLp.toLp 2 (Z.mulVec θ)) = pairedFStatRight π X Z y := by
  rw [pairedFStatRight_def, pairedFStatRight_def]
  exact residNormSq_add_of_mem
    (colSpace_le_augSpace_middle (permVec π X) Z (permRows π Z) (toLp_mulVec_mem_colSpace Z θ))

/-- Linear-model invariance of the left paired F-statistic under $Y = X\beta + Z\theta + \epsilon$
(Section 1.1, Eq. 1): $T_{i,0}(X\beta + Z\theta + \epsilon) = T_{i,0}(\epsilon)$. -/
theorem pairedFStatLeft_linearModel {n p : ℕ} (π : Equiv.Perm (Fin n))
    (X : EuclideanSpace ℝ (Fin n)) (Z : Matrix (Fin n) (Fin p) ℝ) (β : ℝ) (θ : Fin p → ℝ)
    (ε : EuclideanSpace ℝ (Fin n)) :
    pairedFStatLeft π X Z (β • X + WithLp.toLp 2 (Z.mulVec θ) + ε) = pairedFStatLeft π X Z ε := by
  have h1 : β • X + WithLp.toLp 2 (Z.mulVec θ) + ε =
      (ε + β • X) + WithLp.toLp 2 (Z.mulVec θ) := by abel
  rw [h1, pairedFStatLeft_add_mulVec, pairedFStatLeft_def, pairedFStatLeft_def]
  refine residNormSq_add_of_mem ?_
  rw [augSpace_def]
  exact Submodule.mem_sup_left (Submodule.mem_sup_left
    (Submodule.smul_mem _ β (Submodule.mem_span_singleton_self X)))

/-- Linear-model nuisance-effect invariance of the right paired F-statistic under
$Y = X\beta + Z\theta + \epsilon$ (Section 1.1, Eq. 1):
$T_{0,i}(X\beta + Z\theta + \epsilon) = T_{0,i}(X\beta + \epsilon)$. -/
theorem pairedFStatRight_linearModel {n p : ℕ} (π : Equiv.Perm (Fin n))
    (X : EuclideanSpace ℝ (Fin n)) (Z : Matrix (Fin n) (Fin p) ℝ) (β : ℝ) (θ : Fin p → ℝ)
    (ε : EuclideanSpace ℝ (Fin n)) :
    pairedFStatRight π X Z (β • X + WithLp.toLp 2 (Z.mulVec θ) + ε) =
      pairedFStatRight π X Z (β • X + ε) := by
  have h1 : β • X + WithLp.toLp 2 (Z.mulVec θ) + ε =
      (β • X + ε) + WithLp.toLp 2 (Z.mulVec θ) := by abel
  rw [h1, pairedFStatRight_add_mulVec]

/-- Collinearity ordering (Section 1.1, line 176): whenever
$X \in \mathcal{C}(P_{\pi} X, Z, P_{\pi} Z)$, the augmented column spaces satisfy
$\mathcal{C}(X, Z, P_{\pi} Z) \subseteq \mathcal{C}(P_{\pi} X, Z, P_{\pi} Z)$ and hence
$T_{0,i} \le T_{i,0}$. -/
theorem pairedFStatRight_le_pairedFStatLeft_of_mem {n p : ℕ} {π : Equiv.Perm (Fin n)}
    {X : EuclideanSpace ℝ (Fin n)} {Z : Matrix (Fin n) (Fin p) ℝ}
    (hX : X ∈ augSpace (permVec π X) Z (permRows π Z)) (y : EuclideanSpace ℝ (Fin n)) :
    pairedFStatRight π X Z y ≤ pairedFStatLeft π X Z y := by
  rw [pairedFStatLeft_def, pairedFStatRight_def]
  refine residNormSq_anti ?_ y
  rw [augSpace_def]
  refine sup_le (sup_le ?_ (colSpace_le_augSpace_middle _ _ _)) (colSpace_le_augSpace_right _ _ _)
  rw [Submodule.span_singleton_le_iff_mem]
  exact hX

/-- Trivial power under collinearity (Section 1.1, line 176): if $B \ge 1$ and
$X \in \mathcal{C}(P_{\pi_i} X, Z, P_{\pi_i} Z)$ for all $i \in \{1, \dots, B\}$, then
$p_{\mathrm{val}} > 1/2$ for every response vector $y$, so the test never rejects at any level
$\alpha \le 1/2$. -/
theorem conformalPValue_gt_half_of_collinear {n p B : ℕ} (hB : 1 ≤ B)
    {π : Fin B → Equiv.Perm (Fin n)} {X : EuclideanSpace ℝ (Fin n)}
    {Z : Matrix (Fin n) (Fin p) ℝ}
    (hcol : ∀ i : Fin B, X ∈ augSpace (permVec (π i) X) Z (permRows (π i) Z))
    (y : EuclideanSpace ℝ (Fin n)) :
    (1 / 2 : ℝ) <
      conformalPValue (fun i ↦ pairedFStatLeft (π i) X Z y)
        (fun i ↦ pairedFStatRight (π i) X Z y) := by
  classical
  rw [conformalPValue_def]
  have hB_real : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hterm : ∀ i : Fin B,
      (1 / 2 : ℝ) ≤
        (if pairedFStatRight (π i) X Z y < pairedFStatLeft (π i) X Z y then (1 : ℝ) else 0) +
          (if pairedFStatLeft (π i) X Z y = pairedFStatRight (π i) X Z y then (1 / 2 : ℝ) else 0) :=
    fun i ↦ by
      have hle := pairedFStatRight_le_pairedFStatLeft_of_mem (hcol i) y
      rcases lt_or_eq_of_le hle with hlt | heq
      · have hne : pairedFStatLeft (π i) X Z y ≠ pairedFStatRight (π i) X Z y := hlt.ne'
        simp [hlt, hne]
        norm_num
      · simp [heq]
  have hsum : (B : ℝ) * (1 / 2 : ℝ) ≤
      ∑ i : Fin B,
        ((if pairedFStatRight (π i) X Z y < pairedFStatLeft (π i) X Z y then (1 : ℝ) else 0) +
          (if pairedFStatLeft (π i) X Z y = pairedFStatRight (π i) X Z y then (1 / 2 : ℝ)
            else 0)) := by
    calc
      (B : ℝ) * (1 / 2 : ℝ) = ∑ _i : Fin B, (1 / 2 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hterm i
  rw [lt_div_iff₀ (by positivity)]
  linarith

/-- Non-rejection under collinearity (Section 1.1, line 176): under the hypotheses of
`conformalPValue_gt_half_of_collinear`, the test never rejects at any significance level
$\alpha \le 1/2$. -/
theorem not_conformalPValue_le_of_collinear {n p B : ℕ} (hB : 1 ≤ B)
    {π : Fin B → Equiv.Perm (Fin n)} {X : EuclideanSpace ℝ (Fin n)}
    {Z : Matrix (Fin n) (Fin p) ℝ}
    (hcol : ∀ i : Fin B, X ∈ augSpace (permVec (π i) X) Z (permRows (π i) Z))
    (y : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : α ≤ 1 / 2) :
    ¬ conformalPValue (fun i ↦ pairedFStatLeft (π i) X Z y)
        (fun i ↦ pairedFStatRight (π i) X Z y) ≤ α :=
  not_le.mpr (hα.trans_lt (conformalPValue_gt_half_of_collinear hB hcol y))

/-! ### Subgroup Structure and Cardinality (Section 2.1 and Appendix A.1) -/

/-- Canonical bijection
$\mathcal{S}_{n \mid \mathcal{R}} \simeq \mathcal{S}_{[n] \setminus \mathcal{R}}$
restricting a fixed-row permutation to the unfixed row indices. -/
noncomputable def fixedRowSubgroupEquiv {n : ℕ} (R : Finset (Fin n)) :
    fixedRowSubgroup R ≃ Equiv.Perm {i : Fin n // i ∉ R} where
  toFun π :=
    { toFun := fun x ↦ ⟨π.1 x.1, fun hx ↦
        x.2 (π.1.injective ((mem_fixedRowSubgroup_iff.mp π.2) _ hx) ▸ hx)⟩
      invFun := fun x ↦ ⟨π.1.symm x.1, fun hx ↦
        x.2 (by
          have h := (mem_fixedRowSubgroup_iff.mp π.2) _ hx
          rw [Equiv.apply_symm_apply] at h
          exact h ▸ hx)⟩
      left_inv := fun x ↦ Subtype.ext (Equiv.symm_apply_apply π.1 x.1)
      right_inv := fun x ↦ Subtype.ext (Equiv.apply_symm_apply π.1 x.1) }
  invFun τ :=
    ⟨{ toFun := fun i ↦ if hi : i ∈ R then i else (τ ⟨i, hi⟩).1
       invFun := fun i ↦ if hi : i ∈ R then i else (τ.symm ⟨i, hi⟩).1
       left_inv := fun i ↦ by
         dsimp only
         split_ifs with hi hτ
         · rfl
         · exact absurd hτ (τ ⟨i, hi⟩).2
         · exact Subtype.ext_iff.mp (τ.symm_apply_apply ⟨i, hi⟩)
       right_inv := fun i ↦ by
         dsimp only
         split_ifs with hi hτ
         · rfl
         · exact absurd hτ (τ.symm ⟨i, hi⟩).2
         · exact Subtype.ext_iff.mp (τ.apply_symm_apply ⟨i, hi⟩) },
     mem_fixedRowSubgroup_iff.mpr fun i hi ↦ by
       dsimp only [Equiv.coe_fn_mk]
       split_ifs
       rfl⟩
  left_inv π := by
    ext i
    dsimp only [Equiv.coe_fn_mk]
    split_ifs with hi
    · exact congrArg Fin.val (mem_fixedRowSubgroup_iff.mp π.2 i hi).symm
    · rfl
  right_inv τ := by
    ext ⟨i, hi⟩
    dsimp only [Equiv.coe_fn_mk]
    split_ifs
    rfl

/-- Order of the fixed-row permutation subgroup:
$|\mathcal{S}_{n \mid \mathcal{R}}| = (n - |\mathcal{R}|)!$. -/
theorem card_fixedRowSubgroup {n : ℕ} (R : Finset (Fin n)) :
    Fintype.card (fixedRowSubgroup R) = (n - R.card)! := by
  rw [Fintype.card_congr (fixedRowSubgroupEquiv R), Fintype.card_perm,
    Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

/-- Characterization of the trailing fixed-row subgroup $\mathcal{S}_{n \mid \{n-s+1, \dots, n\}}$
from Appendix A.1. -/
theorem mem_fixedRowSubgroup_tail_iff {n s : ℕ} {π : Equiv.Perm (Fin n)} :
    π ∈ fixedRowSubgroup (Finset.univ.filter (fun i : Fin n ↦ n - s ≤ i.1)) ↔
      ∀ i : Fin n, n - s ≤ i.1 → π i = i := by
  simp [mem_fixedRowSubgroup_iff]

/-! ### Orthogonal Permutation Equivalence and Transferability (Section 2.2, Condition 1) -/

/-- Orthogonal linear isometry $v \mapsto P_\pi v$ on $\mathbb{R}^n$. -/
noncomputable def permLinearEquiv {n : ℕ} (π : Equiv.Perm (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun := permVec π
  invFun := permVec π⁻¹
  map_add' := permVec_add π
  map_smul' := permVec_smul π
  left_inv v := by rw [← permVec_mul, mul_inv_cancel, permVec_one]
  right_inv v := by rw [← permVec_mul, inv_mul_cancel, permVec_one]
  norm_map' := permVec_norm π

@[simp]
theorem permLinearEquiv_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
    permLinearEquiv π v = permVec π v := by
  simp only [permLinearEquiv, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk]

/-- Measurability of the row-permutation action $v \mapsto P_\sigma v$ on $\mathbb{R}^n$. -/
theorem measurable_permVec {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Measurable (permVec σ) := by
  have heq : permVec σ = ⇑(permLinearEquiv σ) := by
    ext v
    simp
  rw [heq]
  exact (permLinearEquiv σ).continuous.measurable

private lemma colSpace_permRows {n p : ℕ} (σ : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin p) ℝ) :
    colSpace (permRows σ M) = (colSpace M).map (permLinearEquiv σ).toLinearMap := by
  rw [colSpace_def, colSpace_def, Submodule.map_span]
  congr 1
  ext v
  simp only [Set.mem_range, Set.mem_image]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨matrixCol M j, ⟨j, rfl⟩, permVec_matrixCol σ M j⟩
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨j, (permVec_matrixCol σ M j).symm⟩

private lemma residNormSq_map_linearIsometryEquiv {n : ℕ}
    (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n)) :
    residNormSq (K.map e.toLinearMap) (e w) = residNormSq K w := by
  have hproj : (K.map e.toLinearMap).starProjection (e w) = e (K.starProjection w) := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := K.map e.toLinearMap) ?_ ?_
    · exact Submodule.mem_map_of_mem (Submodule.starProjection_apply_mem K w)
    · rintro _ ⟨k, hk, rfl⟩
      change inner ℝ (e w - e (K.starProjection w)) (e k) = 0
      rw [← map_sub, e.inner_map_map]
      exact Submodule.starProjection_inner_eq_zero w k hk
  rw [residNormSq_def, residNormSq_def, residProj_def, residProj_def,
    Submodule.starProjection_orthogonal (U := K.map e.toLinearMap),
    Submodule.starProjection_orthogonal (U := K),
    sub_apply, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
    hproj, ← map_sub, e.norm_map]

/-- Verification of Condition 1 (`condition:transfer`): the paired F-statistic kernel
$T(\pi_1, \pi_2; X, Z, \epsilon) = \|(I - H_{P_{\pi_2} X, P_{\pi_2} Z, P_{\pi_1} Z})\epsilon\|_2^2$
satisfies transferability $T(\pi_1, \pi_2; X, Z, P_\sigma \epsilon) =
T(\pi_1 \sigma^{-1}, \pi_2 \sigma^{-1}; X, Z, \epsilon)$. -/
theorem pairedFStatKernel_satisfiesTransferability {n p : ℕ} :
    SatisfiesTransferability (pairedFStatKernel (n := n) (p := p)) := by
  rw [satisfiesTransferability_iff]
  intro π₁ π₂ σ X Z ε
  let e := permLinearEquiv σ⁻¹
  have he_eps : e (permVec σ ε) = ε := by
    simp [e, ← permVec_mul]
  have haug :
      augSpace (permVec (π₂ * σ⁻¹) X) (permRows (π₂ * σ⁻¹) Z) (permRows (π₁ * σ⁻¹) Z) =
        (augSpace (permVec π₂ X) (permRows π₂ Z) (permRows π₁ Z)).map e.toLinearMap := by
    rw [augSpace_def, augSpace_def, permVec_mul, permRows_mul, permRows_mul,
      Submodule.map_sup, Submodule.map_sup, Submodule.map_span, Set.image_singleton,
      ← colSpace_permRows, ← colSpace_permRows]
    simp [e]
  rw [pairedFStatKernel_def, pairedFStatKernel_def, haug]
  nth_rw 2 [← he_eps]
  exact (residNormSq_map_linearIsometryEquiv e _ (permVec σ ε)).symm

/-- Null residual norm reduction under invariant nuisance covariates: when $P_\pi Z = Z$ for all
$\pi \in \mathcal{S}_{n \mid \mathcal{R}}$ and $Y = Z\theta + \epsilon$, the paired F-statistics
reduce to $T_{i,0} = \|(I - H_{X,Z})\epsilon\|_2^2$ and
$T_{0,i} = \|(I - H_{X,Z}) P_{\pi_i}^{-1}\epsilon\|_2^2$. -/
theorem pairedFStat_eq_nullResid_of_permRows_eq {n p : ℕ}
    (X : EuclideanSpace ℝ (Fin n)) (Z : Matrix (Fin n) (Fin p) ℝ) (θ : Fin p → ℝ)
    (R : Finset (Fin n)) (hZ : ∀ π ∈ fixedRowSubgroup R, permRows π Z = Z)
    (π : fixedRowSubgroup R) (ε : EuclideanSpace ℝ (Fin n)) :
    pairedFStatLeft π.1 X Z (WithLp.toLp 2 (Z.mulVec θ) + ε) =
        residNormSq ((ℝ ∙ X) ⊔ colSpace Z) ε ∧
      pairedFStatRight π.1 X Z (WithLp.toLp 2 (Z.mulVec θ) + ε) =
        residNormSq ((ℝ ∙ X) ⊔ colSpace Z) (permVec π.1⁻¹ ε) := by
  have haug_Z : augSpace X Z Z = (ℝ ∙ X) ⊔ colSpace Z := by
    rw [augSpace_def, sup_assoc, sup_idem]
  refine ⟨?_, ?_⟩
  · rw [add_comm, pairedFStatLeft_add_mulVec, pairedFStatLeft_def, hZ π.1 π.2, haug_Z]
  · rw [add_comm, pairedFStatRight_add_mulVec, pairedFStatRight_def]
    let e := permLinearEquiv π.1⁻¹
    have hmap :
        (augSpace (permVec π.1 X) Z (permRows π.1 Z)).map e.toLinearMap =
          (ℝ ∙ X) ⊔ colSpace Z := by
      rw [augSpace_def, Submodule.map_sup, Submodule.map_sup, Submodule.map_span,
        Set.image_singleton, ← colSpace_permRows, ← colSpace_permRows, ← permRows_mul,
        hZ π.1⁻¹ (inv_mem π.2), hZ (π.1 * π.1⁻¹) (mul_mem π.2 (inv_mem π.2)),
        show (e.toLinearEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
            (permVec π.1 X) = X by
          change permLinearEquiv π.1⁻¹ (permVec π.1 X) = X
          simp [← permVec_mul],
        sup_assoc, sup_idem]
    have hstep := residNormSq_map_linearIsometryEquiv e
      (augSpace (permVec π.1 X) Z (permRows π.1 Z)) ε
    rw [hmap] at hstep
    simpa [e] using hstep.symm

/-! ### Finite-Sample Validity (Theorem 1, Section 2.2 and Appendix A.1) -/

/-- Exchangeability of the noise distribution $P$ on $\mathbb{R}^n$:
$P \circ P_\sigma^{-1} = P$ for all $\sigma \in \mathcal{S}_n$. -/
def IsExchangeableNoise {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), P.map (permVec σ) = P

theorem isExchangeableNoise_def {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n))) :
    IsExchangeableNoise P = ∀ σ : Equiv.Perm (Fin n), P.map (permVec σ) = P := by
  simp only [IsExchangeableNoise]

@[simp]
theorem isExchangeableNoise_iff {n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin n))} :
    IsExchangeableNoise P ↔ ∀ σ : Equiv.Perm (Fin n), P.map (permVec σ) = P := by
  simp only [IsExchangeableNoise]

/-- Joint law $P \otimes \mathrm{Unif}(\mathcal{S}_{n \mid \mathcal{R}})^{\otimes B}$ of the noise
vector $\epsilon$ and $B$ independent uniform fixed-row permutations. -/
noncomputable def jointTestLaw {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n)))
    (R : Finset (Fin n)) (B : ℕ) :
    Measure (EuclideanSpace ℝ (Fin n) × (Fin B → fixedRowSubgroup R)) :=
  P.prod (Measure.pi fun _ : Fin B ↦ uniformFixedRowLaw R)

theorem jointTestLaw_def {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n)))
    (R : Finset (Fin n)) (B : ℕ) :
    jointTestLaw P R B = P.prod (Measure.pi fun _ : Fin B ↦ uniformFixedRowLaw R) := by
  simp only [jointTestLaw]

private lemma map_jointTestLaw_swap {n B : ℕ} {P : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure P] (hP : IsExchangeableNoise P) (R : Finset (Fin n)) (b₀ : Fin B) :
    (jointTestLaw P R B).map
      (fun q : EuclideanSpace ℝ (Fin n) × (Fin B → fixedRowSubgroup R) ↦
        (permVec (q.2 b₀).1⁻¹ q.1, mcSwapSubgroup R b₀ q.2)) =
      jointTestLaw P R B := by
  let Q := Measure.pi fun _ : Fin B ↦ uniformFixedRowLaw R
  let ψ : EuclideanSpace ℝ (Fin n) × (Fin B → fixedRowSubgroup R) →
      EuclideanSpace ℝ (Fin n) × (Fin B → fixedRowSubgroup R) :=
    fun q ↦ (permVec (q.2 b₀).1⁻¹ q.1, mcSwapSubgroup R b₀ q.2)
  have hψ : Measurable ψ :=
    Measurable.prodMk
      (measurable_from_prod_countable_left fun π : Fin B → fixedRowSubgroup R ↦
        measurable_permVec (π b₀).1⁻¹)
      ((Measurable.of_discrete (f := mcSwapSubgroup R b₀)).comp measurable_snd)
  rw [jointTestLaw_def]
  ext s hs
  rw [Measure.map_apply hψ hs, Measure.prod_apply_symm (hψ hs), Measure.prod_apply_symm hs]
  have hmapQ : Q.map (mcSwapSubgroup R b₀) = Q := map_pi_uniformFixedRowLaw_mcSwap R b₀
  have hrhs : ∫⁻ π, P ((fun ε ↦ (ε, π)) ⁻¹' s) ∂Q =
      ∫⁻ π, P ((fun ε ↦ (ε, π)) ⁻¹' s) ∂(Q.map (mcSwapSubgroup R b₀)) := by
    rw [hmapQ]
  rw [hrhs, lintegral_map (measurable_measure_prodMk_right hs) .of_discrete]
  refine lintegral_congr fun π ↦ ?_
  have hmeas_pre : MeasurableSet ((fun ε ↦ (ε, mcSwapSubgroup R b₀ π)) ⁻¹' s) :=
    hs.preimage (measurable_id.prodMk measurable_const)
  change P ((permVec (π b₀).1⁻¹) ⁻¹' ((fun ε ↦ (ε, mcSwapSubgroup R b₀ π)) ⁻¹' s)) = _
  rw [← Measure.map_apply (measurable_permVec (π b₀).1⁻¹) hmeas_pre, hP (π b₀).1⁻¹]

/-- **Theorem 1** (`thm:validity`): For any fixed design $(X, Z)$, any row subset $\mathcal{R}$,
any transferable statistic $T$, and any exchangeable noise distribution $P$, the conformal
p-value satisfies $\Pr(p_{\mathrm{val}} \le \alpha \mid \mathcal{H}_0) < 2\alpha$ for all
$\alpha > 0$. -/
theorem theorem1_validity {n p B : ℕ}
    (X : EuclideanSpace ℝ (Fin n)) (Z : Matrix (Fin n) (Fin p) ℝ)
    (R : Finset (Fin n))
    {T : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) →
      EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hT_meas : ∀ π₁ π₂ : Equiv.Perm (Fin n),
      Measurable (fun ε : EuclideanSpace ℝ (Fin n) ↦ T π₁ π₂ X Z ε))
    (hT_trans : SatisfiesTransferability T)
    {P : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P]
    (hP : IsExchangeableNoise P) {α : ℝ} (hα : 0 < α) :
    (jointTestLaw P R B).real
      {q | conformalPValue (fun i ↦ T (q.2 i).1 1 X Z q.1)
             (fun i ↦ T 1 (q.2 i).1 X Z q.1) ≤ α} < 2 * α := by
  classical
  rw [satisfiesTransferability_iff] at hT_trans
  let Ω := EuclideanSpace ℝ (Fin n) × (Fin B → fixedRowSubgroup R)
  let μ := jointTestLaw P R B
  have hμ_prob : IsProbabilityMeasure μ := by
    dsimp [μ]
    rw [jointTestLaw_def]
    infer_instance
  let πExt (π : Fin B → fixedRowSubgroup R) : Fin (B + 1) → fixedRowSubgroup R :=
    Fin.cons (α := fun _ ↦ fixedRowSubgroup R) 1 π
  let statMat (q : Ω) (k l : Fin (B + 1)) : ℝ :=
    T (πExt q.2 k).1 (πExt q.2 l).1 X Z q.1
  let E : Set Ω := {q | halfTieRankSum (statMat q) 0 ≤ α * ((B : ℝ) + 1)}
  have hE_eq :
      {q | conformalPValue (fun i ↦ T (q.2 i).1 1 X Z q.1)
             (fun i ↦ T 1 (q.2 i).1 X Z q.1) ≤ α} = E := by
    ext q
    simp only [Set.mem_ofPred_eq, E, halfTieRankSum_zero_eq, statMat, πExt, Fin.cons_zero,
      Fin.cons_succ, OneMemClass.coe_one]
    have hBpos : (0 : ℝ) < (B : ℝ) + 1 := by positivity
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  rw [hE_eq]
  have hstat_meas : ∀ k l : Fin (B + 1), Measurable fun q : Ω ↦ statMat q k l := fun k l ↦
    measurable_from_prod_countable_left fun π ↦ hT_meas (πExt π k).1 (πExt π l).1
  have hrank_meas : ∀ l : Fin (B + 1), Measurable fun q : Ω ↦ halfTieRankSum (statMat q) l :=
    fun l ↦ measurable_const.add (Finset.measurable_sum Finset.univ fun k _ ↦
      (Measurable.ite (measurableSet_lt (hstat_meas l k) (hstat_meas k l))
        measurable_const measurable_const).add
      (Measurable.ite (measurableSet_eq_fun (hstat_meas k l) (hstat_meas l k))
        measurable_const measurable_const))
  have hE_meas : MeasurableSet E := measurableSet_le (hrank_meas 0) measurable_const
  let Φ : Fin (B + 1) → Ω → Ω :=
    Fin.cases id fun b₀ q ↦ (permVec (q.2 b₀).1⁻¹ q.1, mcSwapSubgroup R b₀ q.2)
  have hΦ_meas : ∀ l : Fin (B + 1), Measurable (Φ l) :=
    Fin.cases measurable_id fun b₀ ↦
      Measurable.prodMk
        (measurable_from_prod_countable_left fun π ↦ measurable_permVec (π b₀).1⁻¹)
        ((Measurable.of_discrete (f := mcSwapSubgroup R b₀)).comp measurable_snd)
  have hΦ_map : ∀ l : Fin (B + 1), μ.map (Φ l) = μ :=
    Fin.cases Measure.map_id fun b₀ ↦ map_jointTestLaw_swap hP R b₀
  have hΦ_rank : ∀ (l : Fin (B + 1)) (q : Ω),
      halfTieRankSum (statMat (Φ l q)) 0 = halfTieRankSum (statMat q) l := by
    refine Fin.cases (fun _ ↦ rfl) fun b₀ q ↦ ?_
    let σ₀ : Equiv.Perm (Fin (B + 1)) := Equiv.swap 0 b₀.succ
    have hcons : ∀ j : Fin (B + 1),
        (πExt (mcSwapSubgroup R b₀ q.2) j).1 = (πExt q.2 (σ₀ j)).1 * (q.2 b₀).1⁻¹ :=
      Fin.cases (by simp [πExt, σ₀]) fun b ↦ by
        by_cases hb : b = b₀
        · subst hb
          simp [πExt, mcSwapSubgroup, σ₀]
        · simp [πExt, mcSwapSubgroup, hb, σ₀,
            Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero b) ((Fin.succ_injective B).ne hb)]
    have hmat : ∀ j₁ j₂ : Fin (B + 1),
        statMat (Φ b₀.succ q) j₁ j₂ = statMat q (σ₀ j₁) (σ₀ j₂) := fun j₁ j₂ ↦ by
      dsimp [Φ, statMat]
      rw [hcons j₁, hcons j₂, ← hT_trans, ← permVec_mul, inv_mul_cancel, permVec_one]
    simp only [halfTieRankSum, halfTieScore, hmat]
    have hσ₀ : σ₀ 0 = b₀.succ := Equiv.swap_apply_left 0 b₀.succ
    simp only [hσ₀]
    congr 1
    exact Equiv.sum_comp σ₀ fun k ↦
      (if statMat q b₀.succ k < statMat q k b₀.succ then (1 : ℝ) else 0) +
        (if statMat q k b₀.succ = statMat q b₀.succ k then (1 / 2 : ℝ) else 0)
  have hΦ_real : ∀ l : Fin (B + 1), μ.real (Φ l ⁻¹' E) = μ.real E := fun l ↦ by
    rw [Measure.real, ← Measure.map_apply (hΦ_meas l) hE_meas, hΦ_map l, ← Measure.real]
  have hint : ∀ l : Fin (B + 1), Integrable ((Φ l ⁻¹' E).indicator (1 : Ω → ℝ)) μ := fun l ↦
    (integrable_const (1 : ℝ)).indicator (hE_meas.preimage (hΦ_meas l))
  have hsum_eq :
      ((B : ℝ) + 1) * μ.real E =
        ∫ q, (∑ l : Fin (B + 1), (Φ l ⁻¹' E).indicator (1 : Ω → ℝ) q) ∂μ := by
    have hcard : (((Finset.univ : Finset (Fin (B + 1))).card : ℕ) : ℝ) = (B : ℝ) + 1 := by
      simp
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const,
      Finset.sum_congr rfl fun l _ ↦ (hΦ_real l).symm,
      Finset.sum_congr rfl fun l _ ↦ (integral_indicator_one (hE_meas.preimage (hΦ_meas l))).symm,
      ← integral_finsetSum Finset.univ fun l _ ↦ hint l]
  let C : ℝ := 2 * α * ((B : ℝ) + 1)
  have hC_pos : 0 < C := by positivity
  let M_cap : ℝ :=
    (Finset.Iic (B + 1)).sup' ⟨0, by simp⟩ fun k ↦ if (k : ℝ) < C then (k : ℝ) else 0
  have hM_lt : M_cap < C := by
    dsimp [M_cap]
    rw [Finset.sup'_lt_iff ⟨0, by simp⟩]
    intro k _
    split_ifs with hk
    · exact hk
    · exact hC_pos
  have hpt_le : ∀ q : Ω,
      (∑ l : Fin (B + 1), (Φ l ⁻¹' E).indicator (1 : Ω → ℝ) q) ≤ M_cap := fun q ↦ by
    have hsum_card :
        (∑ l : Fin (B + 1), (Φ l ⁻¹' E).indicator (1 : Ω → ℝ) q) =
          (((Finset.univ.filter fun l : Fin (B + 1) ↦
              halfTieRankSum (statMat q) l ≤ α * ((B : ℝ) + 1)).card : ℕ) : ℝ) := by
      simp [Set.indicator_apply, E, hΦ_rank]
    rw [hsum_card]
    set k := (Finset.univ.filter fun l : Fin (B + 1) ↦
      halfTieRankSum (statMat q) l ≤ α * ((B : ℝ) + 1)).card
    have hk_le : k ≤ B + 1 := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin (B + 1))) _
    have hk_lt : (k : ℝ) < C := card_halfTieRankSum_le_lt (statMat q) hα
    have hle_sup : (if (k : ℝ) < C then (k : ℝ) else 0) ≤ M_cap :=
      Finset.le_sup' (f := fun m : ℕ ↦ if (m : ℝ) < C then (m : ℝ) else 0)
        (Finset.mem_Iic.mpr hk_le)
    rwa [ite_eq_left_iff.mpr fun h ↦ absurd hk_lt h] at hle_sup
  have hint_le :
      ∫ q, (∑ l : Fin (B + 1), (Φ l ⁻¹' E).indicator (1 : Ω → ℝ) q) ∂μ ≤ M_cap := by
    simpa using integral_mono (integrable_finsetSum Finset.univ fun l _ ↦ hint l)
      (integrable_const M_cap) hpt_le
  have hBpos : (0 : ℝ) < (B : ℝ) + 1 := by positivity
  have hmul_lt : ((B : ℝ) + 1) * μ.real E < 2 * α * ((B : ℝ) + 1) := by
    linarith
  nlinarith

private lemma pairedFStatLeft_eq_kernel {n p : ℕ} (π : Equiv.Perm (Fin n))
    (X : EuclideanSpace ℝ (Fin n)) (Z : Matrix (Fin n) (Fin p) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    pairedFStatLeft π X Z y = pairedFStatKernel π 1 X Z y := by
  rw [pairedFStatLeft_def, pairedFStatKernel_def, permVec_one, permRows_one]

private lemma pairedFStatRight_eq_kernel {n p : ℕ} (π : Equiv.Perm (Fin n))
    (X : EuclideanSpace ℝ (Fin n)) (Z : Matrix (Fin n) (Fin p) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    pairedFStatRight π X Z y = pairedFStatKernel 1 π X Z y := by
  rw [pairedFStatRight_def, pairedFStatKernel_def, permRows_one, augSpace_def, augSpace_def]
  congr 1
  ac_rfl

/-- Specialization of Theorem 1 to paired F-statistics (`pairedFStatLeft`, `pairedFStatRight`)
under the null linear model $Y = Z\theta + \epsilon$ ($\beta = 0$). -/
theorem theorem1_validity_pairedFStat {n p B : ℕ}
    (X : EuclideanSpace ℝ (Fin n)) (Z : Matrix (Fin n) (Fin p) ℝ) (θ : Fin p → ℝ)
    (R : Finset (Fin n)) {P : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P]
    (hP : IsExchangeableNoise P) {α : ℝ} (hα : 0 < α) :
    (jointTestLaw P R B).real
      {q | conformalPValue
             (fun i ↦ pairedFStatLeft (q.2 i).1 X Z (WithLp.toLp 2 (Z.mulVec θ) + q.1))
             (fun i ↦ pairedFStatRight (q.2 i).1 X Z (WithLp.toLp 2 (Z.mulVec θ) + q.1)) ≤ α} <
      2 * α := by
  have hmeas : ∀ π₁ π₂ : Equiv.Perm (Fin n),
      Measurable (fun ε : EuclideanSpace ℝ (Fin n) ↦ pairedFStatKernel π₁ π₂ X Z ε) :=
    fun π₁ π₂ ↦ by
      let K := augSpace (permVec π₂ X) (permRows π₂ Z) (permRows π₁ Z)
      have hfun : (fun ε : EuclideanSpace ℝ (Fin n) ↦ pairedFStatKernel π₁ π₂ X Z ε) =
          fun ε ↦ ‖Kᗮ.starProjection ε‖ ^ 2 := by
        ext ε
        simp [pairedFStatKernel_def, residNormSq_def, residProj_def, K]
      rw [hfun]
      exact ((Kᗮ.starProjection.continuous.norm).pow 2).measurable
  have hset :
      {q : EuclideanSpace ℝ (Fin n) × (Fin B → fixedRowSubgroup R) |
        conformalPValue
          (fun i ↦ pairedFStatLeft (q.2 i).1 X Z (WithLp.toLp 2 (Z.mulVec θ) + q.1))
          (fun i ↦ pairedFStatRight (q.2 i).1 X Z (WithLp.toLp 2 (Z.mulVec θ) + q.1)) ≤ α} =
      {q | conformalPValue (fun i ↦ pairedFStatKernel (q.2 i).1 1 X Z q.1)
             (fun i ↦ pairedFStatKernel 1 (q.2 i).1 X Z q.1) ≤ α} := by
    ext q
    simp only [Set.mem_ofPred_eq]
    have hL : (fun i ↦ pairedFStatLeft (q.2 i).1 X Z (WithLp.toLp 2 (Z.mulVec θ) + q.1)) =
        fun i ↦ pairedFStatKernel (q.2 i).1 1 X Z q.1 := by
      ext i
      rw [add_comm, pairedFStatLeft_add_mulVec, pairedFStatLeft_eq_kernel]
    have hR : (fun i ↦ pairedFStatRight (q.2 i).1 X Z (WithLp.toLp 2 (Z.mulVec θ) + q.1)) =
        fun i ↦ pairedFStatKernel 1 (q.2 i).1 X Z q.1 := by
      ext i
      rw [add_comm, pairedFStatRight_add_mulVec, pairedFStatRight_eq_kernel]
    rw [hL, hR]
  rw [hset]
  exact theorem1_validity X Z R hmeas pairedFStatKernel_satisfiesTransferability hP hα

end

end Papers.arxiv_2506_02906
