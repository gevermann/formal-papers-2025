module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheyuan Lai, Michael C. H. Choi,
   "Information-theoretic coordinate subset and partition selection of multivariate Markov
   chains via submodular optimization", arXiv:2503.23340, https://arxiv.org/abs/2503.23340, DOI:
   https://doi.org/10.1007/s10878-026-01417-4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.LocalSearch
public import Papers.arxiv_2503_23340.GeneralizedDistortedGreedy
public import Papers.arxiv_2503_23340.Models
public import Papers.arxiv_2503_23340.PartitionTensor

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ergodic Multivariate Markov Chain Counterexamples for Source Discrepancies

This module constructs finite multivariate ergodic Markov chain counterexamples (on `CoordSpace`
with full-support stationary distributions and strictly positive transition kernels) witnessing
every compiled statement discrepancy recorded in `README.md#formalization-notes`, all proved
under standard Lean axioms:

1. **Non-product stationary distribution**: an eight-state chain `(corrCubeDist t, corrXorMatrix t)`
   on `CoordSpace (fun _ : Fin 3 ↦ Bool)` simultaneously refuting submodularity of
   `keepInEntropyRate` and `distToFact`, supermodularity of `subsetDistToIndep` and
   `leaveOutDistToIndep`, monotonicity of `disjointPairFact`, orthant submodularity of
   `kKeepInEntropyRate` ($k = 2$) and `kDistToFact` ($k = 1$), orthant supermodularity of
   `kDistToIndep` ($k = 2$), and $k$-supermodularity of the complement map at $k = 1$.
2. **Constant $-\beta$ offset versus homogeneous modular costs**: counterexamples on
   `CoordSpace (fun _ : Fin 2 ↦ Bool)` using `(uniformBoolCubeDist 2, coupledFlipMatrix 2 1)`,
   `noisySwapMatrix`, and `noisyParityMatrix`.
3. **Non-strict `≥` local search 2-cycle**: an explicit `{0} ↔ ∅` 2-cycle for `distToFact` on
   `(uniformBoolCubeDist 2, coupledFlipMatrix 2 1)` for every $\varepsilon \in \mathbb{R}$.

## Main declarations

- `xorPerm`, `corrCubeDist`, `corrXorMatrix`, `exists_corrXorMatrix_counterexample`,
  `exists_ergodic_stationary_counterexample_nonproduct`
- `entropyRate_constantOffset_counterexample`, `genEntropyRate_constantOffset_counterexample`,
  `swapPerm`, `noisySwapMatrix`, `exists_noisySwapMatrix_genDistToFact_weight_counterexample`,
  `noisyParityMatrix`, `exists_noisyParityMatrix_genDistToFact_counterexample`
- `distToFact_nonstrict_localSearch_cycle`

## Source correspondence

Source file: `submodular_untracked.tex` (`arXiv:2503.23340`):

- `\label{thm:submod_mc}`, and unlabelled
  lemmas in Sections 3.1, 4.3, 5.3: `exists_corrXorMatrix_counterexample`,
  `exists_ergodic_stationary_counterexample_nonproduct`.
- `\label{cor:entropyrate}`, `\label{cor:gen_dist2fact}`:
  `entropyRate_constantOffset_counterexample`, `genEntropyRate_constantOffset_counterexample`,
  `exists_noisySwapMatrix_genDistToFact_weight_counterexample`,
  `exists_noisyParityMatrix_genDistToFact_counterexample`.
- `\label{alg:local_search}`: `distToFact_nonstrict_localSearch_cycle`.

## Formalization Notes

Each theorem in this module (together with the unshifted-baseline and strict pairwise monotonicity
counterexamples in `Independence.lean` and `Stationarity.lean`) provides a genuine finite ergodic
Markov chain counterexample backing an erratum documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2503_23340

open Finset Matrix Optimization ProbabilityTheory InformationTheory Topology
open scoped BigOperators

/-! ### 1. Eight-State Everywhere-Positive Stationary Non-Product Counterexample -/

section NonProductCounterexample

private lemma isStochasticMatrix_involution_mix_local {α : Type*} [Fintype α] [DecidableEq α]
    (σ : α → α) {π : α → ℝ} (hπ_nn : ∀ x, 0 ≤ π x) (hπ_sum : ∑ x, π x = 1)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    IsStochasticMatrix (Matrix.of fun x y ↦ (1 - t) * (if y = σ x then 1 else 0) + t * π y) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun x y ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (by split_ifs <;> norm_num))
    (mul_nonneg ht.1 (hπ_nn y)), fun x ↦ ?_⟩
  simp_rw [Matrix.of_apply, Finset.sum_add_distrib, ← Finset.mul_sum, hπ_sum]
  have h1 : (∑ y : α, if y = σ x then (1 : ℝ) else 0) = 1 := by simp
  rw [h1]; ring

private lemma isStationaryMeasure_involution_mix_local {α : Type*} [Fintype α] [DecidableEq α]
    {σ : α → α} (hσ : Function.Involutive σ) {π : α → ℝ} (hπ_inv : ∀ x, π (σ x) = π x)
    (hπ_sum : ∑ x, π x = 1) (t : ℝ) :
    IsStationaryMeasure
      (Matrix.of fun x y ↦ (1 - t) * (if y = σ x then 1 else 0) + t * π y) π := by
  rw [isStationaryMeasure_iff]; ext y
  simp only [vecMul, dotProduct, Matrix.of_apply]
  have hswap : ∀ x : α, (if y = σ x then (1 : ℝ) else 0) = if x = σ y then 1 else 0 := fun x ↦ by
    have heq : y = σ x ↔ x = σ y := ⟨fun h ↦ by rw [h, hσ x], fun h ↦ by rw [h, hσ y]⟩
    simp only [heq]
  have hrow : (∑ x : α, π x * ((1 - t) * (if y = σ x then 1 else 0) + t * π y)) =
      (1 - t) * (∑ x : α, π x * (if x = σ y then 1 else 0)) + t * π y * ∑ x : α, π x := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by rw [hswap x]; ring
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
  have hs : (∑ x : α, π x * (if x = σ y then (1 : ℝ) else 0)) = π (σ y) := by
    rw [Finset.sum_eq_single (σ y)]
    · simp
    · intro x _ hx; simp [hx]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  rw [hrow, hs, hπ_inv y, hπ_sum]; ring

/-- Involutive XOR permutation `(x₀, x₁, x₂) ↦ (x₀, x₁, xor x₀ x₂)` on
`CoordSpace fun _ : Fin 3 ↦ Bool`. -/
def xorPerm (x : CoordSpace fun _ : Fin 3 ↦ Bool) : CoordSpace fun _ : Fin 3 ↦ Bool :=
  fun i ↦ if i = 2 then xor (x 0) (x 2) else x i

lemma xorPerm_def (x : CoordSpace fun _ : Fin 3 ↦ Bool) :
    xorPerm x = fun i ↦ if i = 2 then xor (x 0) (x 2) else x i := by rfl

@[simp, grind =] lemma xorPerm_apply_zero (x : CoordSpace fun _ : Fin 3 ↦ Bool) :
    xorPerm x 0 = x 0 := by rfl

@[simp, grind =] lemma xorPerm_apply_one (x : CoordSpace fun _ : Fin 3 ↦ Bool) :
    xorPerm x 1 = x 1 := by rfl

@[simp, grind =] lemma xorPerm_apply_two (x : CoordSpace fun _ : Fin 3 ↦ Bool) :
    xorPerm x 2 = xor (x 0) (x 2) := by rfl

@[simp, grind =] lemma xorPerm_xorPerm (x : CoordSpace fun _ : Fin 3 ↦ Bool) :
    xorPerm (xorPerm x) = x := by
  ext i; fin_cases i <;> simp [xorPerm_apply_zero, xorPerm_apply_one, xorPerm_apply_two]

/-- `xorPerm` is an involution on `CoordSpace fun _ : Fin 3 ↦ Bool`. -/
lemma xorPerm_involutive : Function.Involutive xorPerm := xorPerm_xorPerm

/-- Correlated stationary distribution family on `CoordSpace fun _ : Fin 3 ↦ Bool`:
`(1 - t) * (1/4 if x₀ = x₁ else 0) + t * (1/8)`. -/
noncomputable def corrCubeDist (t : ℝ) (x : CoordSpace fun _ : Fin 3 ↦ Bool) : ℝ :=
  (1 - t) * (if x 0 = x 1 then (1 / 4 : ℝ) else 0) + t * (1 / 8 : ℝ)

lemma corrCubeDist_def (t : ℝ) :
    corrCubeDist t = fun x ↦ (1 - t) * (if x 0 = x 1 then (1 / 4 : ℝ) else 0) + t * (1 / 8 : ℝ) :=
  by rfl

@[simp, grind =] lemma corrCubeDist_apply (t : ℝ) (x : CoordSpace fun _ : Fin 3 ↦ Bool) :
    corrCubeDist t x = (1 - t) * (if x 0 = x 1 then (1 / 4 : ℝ) else 0) + t * (1 / 8 : ℝ) := by rfl

/-- `corrCubeDist t` is invariant under `xorPerm`. -/
lemma corrCubeDist_xorPerm (t : ℝ) (x : CoordSpace fun _ : Fin 3 ↦ Bool) :
    corrCubeDist t (xorPerm x) = corrCubeDist t x := by simp [corrCubeDist_apply]

private def suppState (a b : Bool) : CoordSpace (fun _ : Fin 3 ↦ Bool) :=
  fun i ↦ if i = 2 then b else a

private lemma ext_fin3 {α : Type*} {f g : Fin 3 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) : f = g := by
  ext i; fin_cases i <;> assumption

private lemma sum_corrZero_filter (P : CoordSpace (fun _ : Fin 3 ↦ Bool) → Prop)
    [DecidablePred P] :
    (∑ x : CoordSpace (fun _ : Fin 3 ↦ Bool),
      if x 0 = x 1 ∧ P x then (1 / 4 : ℝ) else 0) =
      (1 / 4 : ℝ) * ((Finset.univ.filter fun ab : Bool × Bool ↦
        P (suppState ab.1 ab.2)).card : ℝ) := by
  have hbij : (∑ x : CoordSpace (fun _ : Fin 3 ↦ Bool),
      if x 0 = x 1 ∧ P x then (1 / 4 : ℝ) else 0) =
      ∑ _ ∈ Finset.univ.filter (fun ab : Bool × Bool ↦ P (suppState ab.1 ab.2)), (1 / 4 : ℝ) := by
    refine Finset.sum_bij_ne_zero (fun x _ _ ↦ (x 0, x 2)) ?_ ?_ ?_ ?_
    · intro x _ hne
      have hcond : x 0 = x 1 ∧ P x := by by_contra h; simp [h] at hne
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [show suppState (x 0) (x 2) = x from ext_fin3 rfl hcond.1 rfl]; exact hcond.2⟩
    · intro x₁ _ hne₁ x₂ _ hne₂ heq
      have h1 : x₁ 0 = x₁ 1 ∧ P x₁ := by by_contra h; simp [h] at hne₁
      have h2 : x₂ 0 = x₂ 1 ∧ P x₂ := by by_contra h; simp [h] at hne₂
      exact ext_fin3 (Prod.ext_iff.mp heq).1
        (h1.1.symm.trans ((Prod.ext_iff.mp heq).1.trans h2.1)) (Prod.ext_iff.mp heq).2
    · rintro ⟨a, b⟩ hab _
      exact ⟨suppState a b, Finset.mem_univ _,
        by simp [suppState, (Finset.mem_filter.mp hab).2], rfl⟩
    · intro x _ hne
      have hcond : x 0 = x 1 ∧ P x := by by_contra h; simp [h] at hne
      simp [hcond]
  rw [hbij, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Total mass of `corrCubeDist t` is `1` for every `t : ℝ`. -/
theorem sum_corrCubeDist (t : ℝ) :
    ∑ x : CoordSpace (fun _ : Fin 3 ↦ Bool), corrCubeDist t x = 1 := by
  have h01 : (∑ x : CoordSpace (fun _ : Fin 3 ↦ Bool),
      if x 0 = x 1 then (1 / 4 : ℝ) else 0) = 1 := by
    have h := sum_corrZero_filter (fun _ ↦ True)
    simp only [and_true, Finset.filter_true] at h; rw [h]; norm_num
  simp_rw [corrCubeDist_apply, Finset.sum_add_distrib, ← Finset.mul_sum, h01]
  have hcard : (∑ _ : CoordSpace (fun _ : Fin 3 ↦ Bool), (1 / 8 : ℝ)) = 1 := by
    simp [Finset.sum_const, Fintype.card_bool, Fintype.card_fin]
  rw [hcard]; ring

private lemma corrCubeDist_nonneg {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (x : CoordSpace (fun _ : Fin 3 ↦ Bool)) : 0 ≤ corrCubeDist t x := by
  rw [corrCubeDist_apply]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (by split_ifs <;> norm_num))
    (mul_nonneg ht.1 (by norm_num))

/-- For `t ∈ Set.Ioo 0 1`, `corrCubeDist t` is a full-support probability distribution. -/
theorem isFullSupportProbDist_corrCubeDist {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    IsFullSupportProbDist (corrCubeDist t) := by
  refine isFullSupportProbDist_iff.mpr
    ⟨isProbDist_iff.mpr ⟨corrCubeDist_nonneg (Set.Ioo_subset_Icc_self ht), sum_corrCubeDist t⟩,
      fun x ↦ ?_⟩
  rw [corrCubeDist_apply]
  have h1 : 0 ≤ (1 - t) * (if x 0 = x 1 then (1 / 4 : ℝ) else 0) :=
    mul_nonneg (sub_nonneg.mpr ht.2.le) (by split_ifs <;> norm_num)
  linarith [mul_pos ht.1 (by norm_num : (0 : ℝ) < 1 / 8)]

/-- Ergodic `corrCubeDist t`-stationary transition matrix on `CoordSpace fun _ : Fin 3 ↦ Bool`:
$P_t(x, y) = (1 - t)\mathbf{1}_{y = \sigma(x)} + t \pi_t(y)$. -/
noncomputable def corrXorMatrix (t : ℝ) :
    Matrix (CoordSpace fun _ : Fin 3 ↦ Bool) (CoordSpace fun _ : Fin 3 ↦ Bool) ℝ :=
  Matrix.of fun x y ↦ (1 - t) * (if y = xorPerm x then 1 else 0) + t * corrCubeDist t y

lemma corrXorMatrix_def (t : ℝ) :
    corrXorMatrix t =
      Matrix.of fun x y ↦ (1 - t) * (if y = xorPerm x then 1 else 0) + t * corrCubeDist t y :=
  by rfl

@[simp, grind =] lemma corrXorMatrix_apply (t : ℝ) (x y : CoordSpace fun _ : Fin 3 ↦ Bool) :
    corrXorMatrix t x y = (1 - t) * (if y = xorPerm x then 1 else 0) + t * corrCubeDist t y :=
  by rfl

/-- For `t ∈ Set.Ioo 0 1`, every entry of `corrXorMatrix t` is strictly positive. -/
theorem corrXorMatrix_pos {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (x y : CoordSpace fun _ : Fin 3 ↦ Bool) : 0 < corrXorMatrix t x y := by
  rw [corrXorMatrix_apply]
  have h1 : 0 ≤ (1 - t) * (if y = xorPerm x then (1 : ℝ) else 0) :=
    mul_nonneg (sub_nonneg.mpr ht.2.le) (by split_ifs <;> norm_num)
  linarith [mul_pos ht.1 ((isFullSupportProbDist_corrCubeDist ht).pos y)]

/-- For `t ∈ Set.Icc 0 1`, `corrXorMatrix t` is row-stochastic. -/
theorem isStochasticMatrix_corrXorMatrix {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    IsStochasticMatrix (corrXorMatrix t) := by
  simpa only [corrXorMatrix_def] using
    isStochasticMatrix_involution_mix_local xorPerm (corrCubeDist_nonneg ht) (sum_corrCubeDist t) ht

/-- `corrCubeDist t` is a stationary distribution of `corrXorMatrix t` for every `t : ℝ`. -/
theorem isStationaryMeasure_corrXorMatrix (t : ℝ) :
    IsStationaryMeasure (corrXorMatrix t) (corrCubeDist t) := by
  simpa only [corrXorMatrix_def] using
    isStationaryMeasure_involution_mix_local xorPerm_involutive (corrCubeDist_xorPerm t)
      (sum_corrCubeDist t) t

private noncomputable def corrEdgeProj (t : ℝ) (S : Finset (Fin 3))
    (p : SubCoordSpace (fun _ : Fin 3 ↦ Bool) S × SubCoordSpace (fun _ : Fin 3 ↦ Bool) S) :
    ℝ :=
  ∑ x : CoordSpace (fun _ : Fin 3 ↦ Bool) with S.restrict x = p.1,
    ∑ y : CoordSpace (fun _ : Fin 3 ↦ Bool) with S.restrict y = p.2,
      corrCubeDist t x * corrXorMatrix t x y

private noncomputable def corrEntropyApprox (t : ℝ) (S : Finset (Fin 3)) : ℝ :=
  finiteShannonEntropy (corrEdgeProj t S) - finiteShannonEntropy (marginalDist (corrCubeDist t) S)

private lemma keepInEntropyRate_corrXorMatrix_eq {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (S : Finset (Fin 3)) :
    keepInEntropyRate (corrCubeDist t) (corrXorMatrix t) S = corrEntropyApprox t S := by
  have hπ := isFullSupportProbDist_corrCubeDist ht
  have hP := isStochasticMatrix_corrXorMatrix (Set.Ioo_subset_Icc_self ht)
  rw [keepInEntropyRate_eq_keepInEdgeEntropy_sub hπ hP S, keepInEdgeEntropy_def, corrEntropyApprox]
  congr 2; ext ⟨xS, yS⟩
  rw [edgeDist_apply, keepInMatrix_apply, mul_div_cancel₀ _ ((hπ.marginalDist S).ne_zero xS),
    corrEdgeProj]

private lemma continuous_corrEntropyApprox (S : Finset (Fin 3)) :
    Continuous (fun t : ℝ ↦ corrEntropyApprox t S) := by
  have hπ : ∀ x, Continuous (fun t : ℝ ↦ corrCubeDist t x) := fun x ↦ by
    have hfun : (fun t : ℝ ↦ corrCubeDist t x) =
        fun t ↦ (1 - t) * (if x 0 = x 1 then (1 / 4 : ℝ) else 0) + t * (1 / 8 : ℝ) :=
      funext fun t ↦ corrCubeDist_apply t x
    rw [hfun]; fun_prop
  have hmat : ∀ x y, Continuous (fun t : ℝ ↦ corrXorMatrix t x y) := fun x y ↦ by
    have hfun : (fun t : ℝ ↦ corrXorMatrix t x y) = fun t ↦
        (1 - t) * (if y = xorPerm x then 1 else 0) + t * corrCubeDist t y :=
      funext fun t ↦ corrXorMatrix_apply t x y
    rw [hfun]
    exact ((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul (hπ y))
  have hedge : ∀ p, Continuous (fun t : ℝ ↦ corrEdgeProj t S p) := fun p ↦
    continuous_finsetSum _ fun x _ ↦ continuous_finsetSum _ fun y _ ↦ (hπ x).mul (hmat x y)
  have hmarg : ∀ xS, Continuous (fun t : ℝ ↦ marginalDist (corrCubeDist t) S xS) := fun xS ↦ by
    have hfun : (fun t : ℝ ↦ marginalDist (corrCubeDist t) S xS) = fun t ↦
        ∑ x : CoordSpace (fun _ : Fin 3 ↦ Bool) with S.restrict x = xS, corrCubeDist t x :=
      funext fun t ↦ marginalDist_apply _ S xS
    rw [hfun]; exact continuous_finsetSum _ fun x _ ↦ hπ x
  have hfun : (fun t : ℝ ↦ corrEntropyApprox t S) = fun t ↦
      (∑ p : SubCoordSpace (fun _ : Fin 3 ↦ Bool) S × SubCoordSpace (fun _ : Fin 3 ↦ Bool) S,
        Real.negMulLog (corrEdgeProj t S p)) -
      (∑ xS : SubCoordSpace (fun _ : Fin 3 ↦ Bool) S,
        Real.negMulLog (marginalDist (corrCubeDist t) S xS)) := by
    ext t; rw [corrEntropyApprox, finiteShannonEntropy_eq_sum_negMulLog,
      finiteShannonEntropy_eq_sum_negMulLog]
  rw [hfun]
  exact (continuous_finsetSum _ fun p _ ↦ Real.continuous_negMulLog.comp (hedge p)).sub
    (continuous_finsetSum _ fun xS _ ↦ Real.continuous_negMulLog.comp (hmarg xS))

private lemma marginalDist_corrCubeDist_zero (S : Finset (Fin 3))
    (xS : SubCoordSpace (fun _ : Fin 3 ↦ Bool) S) :
    marginalDist (corrCubeDist 0) S xS =
      (1 / 4 : ℝ) * ((Finset.univ.filter fun ab : Bool × Bool ↦
        S.restrict (suppState ab.1 ab.2) = xS).card : ℝ) := by
  rw [marginalDist_apply, Finset.sum_filter]
  have hterm : ∀ x : CoordSpace (fun _ : Fin 3 ↦ Bool),
      (if S.restrict x = xS then corrCubeDist 0 x else 0) =
        if x 0 = x 1 ∧ S.restrict x = xS then (1 / 4 : ℝ) else 0 := fun x ↦ by
    simp only [corrCubeDist_apply, sub_zero, one_mul, zero_mul, add_zero]
    by_cases h1 : S.restrict x = xS <;> by_cases h2 : x 0 = x 1 <;> simp [h1, h2]
  simp_rw [hterm]; exact sum_corrZero_filter (fun x ↦ S.restrict x = xS)

private lemma corrEdgeProj_zero (S : Finset (Fin 3))
    (p : SubCoordSpace (fun _ : Fin 3 ↦ Bool) S × SubCoordSpace (fun _ : Fin 3 ↦ Bool) S) :
    corrEdgeProj 0 S p =
      (1 / 4 : ℝ) * ((Finset.univ.filter fun ab : Bool × Bool ↦
        (S.restrict (suppState ab.1 ab.2),
          S.restrict (xorPerm (suppState ab.1 ab.2))) = p).card : ℝ) := by
  rw [corrEdgeProj, Finset.sum_filter]
  have hinner : ∀ x : CoordSpace (fun _ : Fin 3 ↦ Bool),
      (∑ y : CoordSpace (fun _ : Fin 3 ↦ Bool) with S.restrict y = p.2,
        corrCubeDist 0 x * corrXorMatrix 0 x y) =
      if x 0 = x 1 ∧ S.restrict (xorPerm x) = p.2 then (1 / 4 : ℝ) else 0 := fun x ↦ by
    have hprod : ∀ y : CoordSpace (fun _ : Fin 3 ↦ Bool),
        corrCubeDist 0 x * corrXorMatrix 0 x y =
          if y = xorPerm x then (if x 0 = x 1 then (1 / 4 : ℝ) else 0) else 0 := fun y ↦ by
      simp only [corrCubeDist_apply, corrXorMatrix_apply, sub_zero, one_mul, zero_mul, add_zero]
      split_ifs <;> ring
    simp_rw [hprod]
    by_cases hp2 : S.restrict (xorPerm x) = p.2
    · rw [Finset.sum_eq_single (xorPerm x)]
      · simp [hp2]
      · intro y _ hy; simp [hy]
      · intro hm; exact False.elim (hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2⟩))
    · rw [Finset.sum_eq_zero fun y hy ↦ by
        have hne : y ≠ xorPerm x := fun h ↦ hp2 (by rw [← h, (Finset.mem_filter.mp hy).2])
        simp [hne]]
      simp [hp2]
  have houter : ∀ x : CoordSpace (fun _ : Fin 3 ↦ Bool),
      (if S.restrict x = p.1 then
        ∑ y : CoordSpace (fun _ : Fin 3 ↦ Bool) with S.restrict y = p.2,
          corrCubeDist 0 x * corrXorMatrix 0 x y else 0) =
      if x 0 = x 1 ∧ (S.restrict x = p.1 ∧ S.restrict (xorPerm x) = p.2) then
        (1 / 4 : ℝ) else 0 := fun x ↦ by
    rw [hinner x]; split_ifs <;> simp_all
  simp_rw [houter]
  simpa only [Prod.ext_iff] using
    sum_corrZero_filter (fun x ↦ S.restrict x = p.1 ∧ S.restrict (xorPerm x) = p.2)

private lemma finiteShannonEntropy_pushforward_four {α : Type*} [Fintype α] [DecidableEq α]
    (f : Bool × Bool → α) :
    finiteShannonEntropy (fun p : α ↦ (1 / 4 : ℝ) *
        ((Finset.univ.filter fun ab : Bool × Bool ↦ f ab = p).card : ℝ)) =
      ∑ p ∈ Finset.univ.image f, Real.negMulLog ((1 / 4 : ℝ) *
        ((Finset.univ.filter fun ab : Bool × Bool ↦ f ab = p).card : ℝ)) := by
  rw [finiteShannonEntropy_eq_sum_negMulLog]
  refine (Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_).symm
  have hempty : (Finset.univ.filter fun ab : Bool × Bool ↦ f ab = p) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun ab _ hfab ↦
      hp (Finset.mem_image.mpr ⟨ab, Finset.mem_univ _, hfab⟩)
  simp [hempty]

private lemma finiteShannonEntropy_pushforward_const {α : Type*} [Fintype α] [DecidableEq α]
    (c : α) :
    finiteShannonEntropy (fun p : α ↦ (1 / 4 : ℝ) *
          ((Finset.univ.filter fun _ : Bool × Bool ↦ c = p).card : ℝ)) = 0 := by
  rw [finiteShannonEntropy_pushforward_four (fun _ : Bool × Bool ↦ c)]
  have himg : (Finset.univ.image fun _ : Bool × Bool ↦ c) = {c} := by ext p; simp [eq_comm]
  rw [himg, Finset.sum_singleton, show (Finset.univ.filter fun _ : Bool × Bool ↦ c = c) =
      Finset.univ by simp, Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
  norm_num [Real.negMulLog_one]

private lemma finiteShannonEntropy_pushforward_fst_inj {α : Type*} [Fintype α] [DecidableEq α]
    {g : Bool → α} (hg : Function.Injective g) :
    finiteShannonEntropy (fun p : α ↦ (1 / 4 : ℝ) *
          ((Finset.univ.filter fun ab : Bool × Bool ↦ g ab.1 = p).card : ℝ)) = Real.log 2 := by
  rw [finiteShannonEntropy_pushforward_four (fun ab : Bool × Bool ↦ g ab.1)]
  have himg : (Finset.univ.image fun ab : Bool × Bool ↦ g ab.1) = Finset.univ.image g := by
    ext p; simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
    exact ⟨fun ⟨a, _, h⟩ ↦ ⟨a, h⟩, fun ⟨a, h⟩ ↦ ⟨a, false, h⟩⟩
  rw [himg, Finset.sum_image (fun a _ b _ hab ↦ hg hab)]
  have hcard : ∀ a : Bool,
      (Finset.univ.filter fun ab : Bool × Bool ↦ g ab.1 = g a).card = 2 := fun a ↦ by
    have hfilt : (Finset.univ.filter fun ab : Bool × Bool ↦ g ab.1 = g a) =
        ({a} : Finset Bool) ×ˢ Finset.univ := by
      ext ⟨u, v⟩; cases v <;> simp [hg.eq_iff]
    rw [hfilt, Finset.card_product, Finset.card_singleton, Finset.card_univ, Fintype.card_bool]
  simp_rw [hcard]; rw [Fintype.sum_bool]
  norm_num [Real.negMulLog]; rw [one_div, Real.log_inv]; ring

private lemma finiteShannonEntropy_pushforward_snd_inj {α : Type*} [Fintype α] [DecidableEq α]
    {g : Bool → α} (hg : Function.Injective g) :
    finiteShannonEntropy (fun p : α ↦ (1 / 4 : ℝ) *
          ((Finset.univ.filter fun ab : Bool × Bool ↦ g ab.2 = p).card : ℝ)) = Real.log 2 := by
  have hswap : ∀ p : α, (Finset.univ.filter fun ab : Bool × Bool ↦ g ab.2 = p).card =
      (Finset.univ.filter fun ab : Bool × Bool ↦ g ab.1 = p).card := fun p ↦
    Finset.card_bij (fun ab _ ↦ (ab.2, ab.1))
      (fun ab h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩)
      (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun ab h ↦ ⟨(ab.2, ab.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp h).2⟩, rfl⟩)
  simp_rw [hswap]; exact finiteShannonEntropy_pushforward_fst_inj hg

private lemma finiteShannonEntropy_pushforward_inj {α : Type*} [Fintype α] [DecidableEq α]
    {f : Bool × Bool → α} (hf : Function.Injective f) :
    finiteShannonEntropy (fun p : α ↦ (1 / 4 : ℝ) *
          ((Finset.univ.filter fun ab : Bool × Bool ↦ f ab = p).card : ℝ)) = 2 * Real.log 2 := by
  rw [finiteShannonEntropy_pushforward_four f, Finset.sum_image (fun a _ b _ hab ↦ hf hab)]
  have hcard : ∀ ab : Bool × Bool,
      (Finset.univ.filter fun xy : Bool × Bool ↦ f xy = f ab).card = 1 := fun ab ↦ by
    rw [show (Finset.univ.filter fun xy : Bool × Bool ↦ f xy = f ab) = {ab} from by
      ext xy; simp [hf.eq_iff]]
    simp
  simp_rw [hcard]
  have h4 : (∑ _ : Bool × Bool, Real.negMulLog ((1 / 4 : ℝ) * ((1 : ℕ) : ℝ))) =
      4 * Real.negMulLog (1 / 4 : ℝ) := by
    simp [Finset.sum_const, Fintype.card_prod, Fintype.card_bool]
  rw [h4, Real.negMulLog, one_div, Real.log_inv,
    show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
  ring

private lemma corrEntropyApprox_zero_empty : corrEntropyApprox 0 ∅ = 0 := by
  rw [corrEntropyApprox]
  let x₀ : SubCoordSpace (fun _ : Fin 3 ↦ Bool) ∅ := fun i ↦ False.elim (Finset.notMem_empty _ i.2)
  have hmarg : marginalDist (corrCubeDist 0) ∅ = fun xS ↦ (1 / 4 : ℝ) *
      ((Finset.univ.filter fun _ : Bool × Bool ↦ x₀ = xS).card : ℝ) := by
    ext xS; rw [marginalDist_corrCubeDist_zero]; congr 4; ext ⟨a, b⟩
    simp [Subsingleton.elim ((∅ : Finset (Fin 3)).restrict (suppState a b)) x₀]
  have hedge : corrEdgeProj 0 ∅ = fun p ↦ (1 / 4 : ℝ) *
      ((Finset.univ.filter fun _ : Bool × Bool ↦ (x₀, x₀) = p).card : ℝ) := by
    ext p; rw [corrEdgeProj_zero]; congr 4; ext ⟨a, b⟩
    simp [Subsingleton.elim ((∅ : Finset (Fin 3)).restrict (suppState a b)) x₀,
      Subsingleton.elim ((∅ : Finset (Fin 3)).restrict (xorPerm (suppState a b))) x₀]
  rw [hedge, hmarg, finiteShannonEntropy_pushforward_const, finiteShannonEntropy_pushforward_const,
    sub_zero]

private lemma corrEntropyApprox_zero_of_fst {S : Finset (Fin 3)} (h0 : S.Nonempty)
    (hno2 : (2 : Fin 3) ∉ S) : corrEntropyApprox 0 S = 0 := by
  rcases h0 with ⟨i₀, hi₀⟩
  let g : Bool → SubCoordSpace (fun _ : Fin 3 ↦ Bool) S := fun a _ ↦ a
  have hg : Function.Injective g := fun a b h ↦ congrFun h ⟨i₀, hi₀⟩
  have hS : ∀ a b, S.restrict (suppState a b) = g a := fun a b ↦ by
    ext ⟨j, hj⟩; simp [g, suppState, show j ≠ 2 from fun h ↦ hno2 (h ▸ hj)]
  have hX : ∀ a b, S.restrict (xorPerm (suppState a b)) = g a := fun a b ↦ by
    ext ⟨j, hj⟩; have hj2 : j ≠ 2 := fun h ↦ hno2 (h ▸ hj)
    fin_cases j <;> simp_all [g, suppState]
  have hmarg : marginalDist (corrCubeDist 0) S = fun xS ↦ (1 / 4 : ℝ) *
      ((Finset.univ.filter fun ab : Bool × Bool ↦ g ab.1 = xS).card : ℝ) := by
    ext xS; rw [marginalDist_corrCubeDist_zero]; congr 4; ext ⟨a, b⟩; exact by simp [hS]
  have hedge : corrEdgeProj 0 S = fun p ↦ (1 / 4 : ℝ) *
      ((Finset.univ.filter fun ab : Bool × Bool ↦ (g ab.1, g ab.1) = p).card : ℝ) := by
    ext p; rw [corrEdgeProj_zero]; congr 4; ext ⟨a, b⟩; exact by simp [hS, hX]
  rw [corrEntropyApprox, hedge, hmarg,
    finiteShannonEntropy_pushforward_fst_inj (g := fun a ↦ (g a, g a))
      (fun _ _ h ↦ hg (Prod.ext_iff.mp h).1),
    finiteShannonEntropy_pushforward_fst_inj hg, sub_self]

private lemma corrEntropyApprox_zero_singleton_two : corrEntropyApprox 0 {2} = Real.log 2 := by
  let g : Bool → SubCoordSpace (fun _ : Fin 3 ↦ Bool) {2} := fun b _ ↦ b
  have hg : Function.Injective g := fun _ _ h ↦ congrFun h ⟨2, Finset.mem_singleton_self 2⟩
  have hmarg : marginalDist (corrCubeDist 0) {2} = fun xS ↦ (1 / 4 : ℝ) *
      ((Finset.univ.filter fun ab : Bool × Bool ↦ g ab.2 = xS).card : ℝ) := by
    ext xS; rw [marginalDist_corrCubeDist_zero]; congr 4; ext ⟨a, b⟩; dsimp only
    rw [show ({2} : Finset (Fin 3)).restrict (suppState a b) = g b from by
      ext ⟨j, hj⟩; obtain rfl := Finset.mem_singleton.mp hj; rfl]
  let f : Bool × Bool →
      SubCoordSpace (fun _ : Fin 3 ↦ Bool) {2} × SubCoordSpace (fun _ : Fin 3 ↦ Bool) {2} :=
    fun ab ↦ (({2} : Finset (Fin 3)).restrict (suppState ab.1 ab.2),
      ({2} : Finset (Fin 3)).restrict (xorPerm (suppState ab.1 ab.2)))
  have hf : Function.Injective f := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have hb : b₁ = b₂ := by
      simpa [f, suppState] using congrFun (Prod.ext_iff.mp h).1 ⟨2, Finset.mem_singleton_self 2⟩
    subst hb
    have hxor : xor a₁ b₁ = xor a₂ b₁ := by
      simpa [f, xorPerm_apply_two, suppState] using
        congrFun (Prod.ext_iff.mp h).2 ⟨2, Finset.mem_singleton_self 2⟩
    have ha : a₁ = a₂ := by cases a₁ <;> cases a₂ <;> cases b₁ <;> simp at hxor ⊢
    rw [ha]
  rw [corrEntropyApprox, show corrEdgeProj 0 {2} = fun p ↦ (1 / 4 : ℝ) *
      ((Finset.univ.filter fun ab : Bool × Bool ↦ f ab = p).card : ℝ) from
      funext (corrEdgeProj_zero _),
    hmarg, finiteShannonEntropy_pushforward_inj hf, finiteShannonEntropy_pushforward_snd_inj hg]
  ring

private lemma corrEntropyApprox_zero_of_has_two {S : Finset (Fin 3)} (h2 : (2 : Fin 3) ∈ S)
    (h01 : ∃ i ∈ S, i ≠ 2) : corrEntropyApprox 0 S = 0 := by
  rcases h01 with ⟨i₀, hi₀, hi₀2⟩
  let φ : Bool × Bool → SubCoordSpace (fun _ : Fin 3 ↦ Bool) S :=
    fun ab ↦ S.restrict (suppState ab.1 ab.2)
  have hφ : Function.Injective φ := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Prod.ext (by simpa [φ, suppState, hi₀2] using congrFun h ⟨i₀, hi₀⟩)
      (by simpa [φ, suppState] using congrFun h ⟨2, h2⟩)
  let ψ : Bool × Bool →
      SubCoordSpace (fun _ : Fin 3 ↦ Bool) S × SubCoordSpace (fun _ : Fin 3 ↦ Bool) S :=
    fun ab ↦ (φ ab, S.restrict (xorPerm (suppState ab.1 ab.2)))
  rw [corrEntropyApprox, show corrEdgeProj 0 S = fun p ↦ (1 / 4 : ℝ) *
      ((Finset.univ.filter fun ab : Bool × Bool ↦ ψ ab = p).card : ℝ) from
      funext (corrEdgeProj_zero S),
    show marginalDist (corrCubeDist 0) S = fun xS ↦ (1 / 4 : ℝ) *
      ((Finset.univ.filter fun ab : Bool × Bool ↦ φ ab = xS).card : ℝ) from
      funext (marginalDist_corrCubeDist_zero S),
    finiteShannonEntropy_pushforward_inj (fun _ _ h ↦ hφ (Prod.ext_iff.mp h).1),
    finiteShannonEntropy_pushforward_inj hφ, sub_self]

private lemma eventually_sub_pos_nhdsGT {F : ℝ → ℝ} (hcont : Continuous F) (hpos : 0 < F 0) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < F t :=
  (hcont.continuousAt.tendsto.eventually (lt_mem_nhds hpos)).filter_mono nhdsWithin_le_nhds

private lemma eventually_Ioo_nhdsGT : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 :=
  Ioo_mem_nhdsGT zero_lt_one

private lemma corrXorMatrix_not_orthant {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (hOrthPos : 0 < (corrEntropyApprox t Finset.univ - corrEntropyApprox t {1, 2}) -
      (corrEntropyApprox t {0, 2} - corrEntropyApprox t {2})) :
    ¬ IsOrthantSubmodular (kKeepInEntropyRate (corrCubeDist t) (corrXorMatrix t) (k := 2)) ∧
      ¬ IsOrthantSupermodular (kDistToIndep (corrCubeDist t) (corrXorMatrix t) (k := 2)) := by
  have hπ := isFullSupportProbDist_corrCubeDist ht
  have hP := isStochasticMatrix_corrXorMatrix (Set.Ioo_subset_Icc_self ht)
  have hEq := fun U ↦ keepInEntropyRate_corrXorMatrix_eq ht U
  let K_S : KSubpartition 2 (Fin 3) := ⟨fun j ↦ if j = 0 then {2} else ∅,
    fun j₁ j₂ _ ↦ by fin_cases j₁ <;> fin_cases j₂ <;> simp_all [Function.onFun]⟩
  let K_T : KSubpartition 2 (Fin 3) := ⟨fun j ↦ if j = 0 then {1, 2} else ∅,
    fun j₁ j₂ _ ↦ by fin_cases j₁ <;> fin_cases j₂ <;> simp_all [Function.onFun]⟩
  have hK_le : K_S ≤ K_T := fun j ↦ by fin_cases j <;> decide
  have hK_0_not : (0 : Fin 3) ∉ K_T.supp := by
    simp only [KSubpartition.mem_supp_iff, K_T, not_exists]; intro j; fin_cases j <;> decide
  have hK_S_not : (0 : Fin 3) ∉ K_S.supp := fun h ↦ hK_0_not (KSubpartition.supp_mono hK_le h)
  have hKS0 : (K_S.assign 0 0).parts 0 = {0, 2} := by rw [KSubpartition.assign_parts_self]; decide
  have hKT0 : (K_T.assign 0 0).parts 0 = Finset.univ := by
    rw [KSubpartition.assign_parts_self]; decide
  have hKS1 : (K_S.assign 0 0).parts 1 = ∅ := by
    rw [KSubpartition.assign_parts_of_notMem_supp 0 hK_S_not 1]; simp [K_S]
  have hKT1 : (K_T.assign 0 0).parts 1 = ∅ := by
    rw [KSubpartition.assign_parts_of_notMem_supp 0 hK_0_not 1]; simp [K_T]
  refine ⟨fun hort ↦ ?_, fun hort ↦ ?_⟩
  · have h := hort hK_le 0 hK_0_not
    simp only [kMarginalGain_def, kKeepInEntropyRate_eq_sum hπ hP, Fin.sum_univ_two,
      hKS0, hKT0, hKS1, hKT1] at h
    rw [show K_S.parts 0 = {2} from rfl, show K_S.parts 1 = ∅ from rfl,
      show K_T.parts 0 = {1, 2} from rfl, show K_T.parts 1 = ∅ from rfl,
      hEq Finset.univ, hEq {1, 2}, hEq {0, 2}, hEq {2}] at h; linarith
  · have h := hort hK_le 0 hK_0_not
    simp only [kMarginalGain_def, kDistToIndep_eq_sum hπ hP, Fin.sum_univ_two,
      hKS0, hKT0, hKS1, hKT1] at h
    rw [show K_S.parts 0 = {2} from rfl, show K_S.parts 1 = ∅ from rfl,
      show K_T.parts 0 = {1, 2} from rfl, show K_T.parts 1 = ∅ from rfl] at h
    have he := fun U ↦ subsetDistToIndep_eq_sum_keepInEntropyRate_sub hπ hP U
    rw [he Finset.univ, he {1, 2}, he {0, 2}, he {2}, he ∅] at h
    have hsum012 : (∑ i ∈ (Finset.univ : Finset (Fin 3)),
          keepInEntropyRate (corrCubeDist t) (corrXorMatrix t) {i}) -
        (∑ i ∈ ({1, 2} : Finset (Fin 3)),
          keepInEntropyRate (corrCubeDist t) (corrXorMatrix t) {i}) =
        keepInEntropyRate (corrCubeDist t) (corrXorMatrix t) {0} := by
      rw [show (Finset.univ : Finset (Fin 3)) = insert 0 {1, 2} by decide,
        Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)))]; ring
    have hsum02 : (∑ i ∈ ({0, 2} : Finset (Fin 3)),
          keepInEntropyRate (corrCubeDist t) (corrXorMatrix t) {i}) -
        (∑ i ∈ ({2} : Finset (Fin 3)),
          keepInEntropyRate (corrCubeDist t) (corrXorMatrix t) {i}) =
        keepInEntropyRate (corrCubeDist t) (corrXorMatrix t) {0} := by
      rw [show ({0, 2} : Finset (Fin 3)) = insert 0 {2} by decide,
        Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({2} : Finset (Fin 3)))]; ring
    have hlin : keepInEntropyRate (corrCubeDist t) (corrXorMatrix t) {0, 2} -
        keepInEntropyRate (corrCubeDist t) (corrXorMatrix t) {2} <
        keepInEntropyRate (corrCubeDist t) (corrXorMatrix t) Finset.univ -
          keepInEntropyRate (corrCubeDist t) (corrXorMatrix t) {1, 2} := by
      rw [hEq Finset.univ, hEq {1, 2}, hEq {0, 2}, hEq {2}]; exact sub_pos.mp hOrthPos
    linarith [hsum012, hsum02]

/-- For `t ∈ (0, 1)` sufficiently close to `0`, the ergodic stationary Markov chain
`(corrCubeDist t, corrXorMatrix t)` simultaneously refutes submodularity of `keepInEntropyRate` and
`distToFact`, supermodularity of `subsetDistToIndep` and `leaveOutDistToIndep`, monotonicity of
`disjointPairFact`, orthant submodularity of `kKeepInEntropyRate` (`k = 2`) and `kDistToFact`
(`k = 1`), orthant supermodularity of `kDistToIndep` (`k = 2`), and `k`-supermodularity of the
complement distance-to-independence map at `k = 1`. -/
theorem exists_corrXorMatrix_counterexample :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      let π := corrCubeDist t
      let P := corrXorMatrix t
      let V₁ : KSubpartition 1 (Fin 3) := KSubpartition.finOneOrderIso.symm Finset.univ
      IsFullSupportProbDist π ∧ IsStochasticMatrix P ∧ (∀ x y, 0 < P x y) ∧
        IsStationaryMeasure P π ∧
        ¬ TauCeti.IsSubmodular (keepInEntropyRate π P) ∧
        ¬ TauCeti.IsSubmodular (distToFact π P) ∧
        ¬ TauCeti.IsSubmodular (fun A ↦ -subsetDistToIndep π P A) ∧
        ¬ TauCeti.IsSubmodular (fun A ↦ -leaveOutDistToIndep π P A) ∧
        disjointPairFact π P ({0} : Finset (Fin 3)) ({1, 2} : Finset (Fin 3)) <
          disjointPairFact π P ({0} : Finset (Fin 3)) ({2} : Finset (Fin 3)) ∧
        ¬ IsOrthantSubmodular (kKeepInEntropyRate π P (k := 2)) ∧
        ¬ IsOrthantSubmodular (kDistToFact π P (k := 1)) ∧
        ¬ IsOrthantSupermodular (kDistToIndep π P (k := 2)) ∧
        ¬ IsKSupermodular (fun S : KSubpartition 1 (Fin 3) ↦ kDistToIndep π P (V₁.complIn S)) := by
  let S₀₂ : Finset (Fin 3) := {0, 2}; let S₁₂ : Finset (Fin 3) := {1, 2}
  let S₀₁₂ : Finset (Fin 3) := Finset.univ; let S₀₁ : Finset (Fin 3) := {0, 1}
  let S₀ : Finset (Fin 3) := {0}; let S₁ : Finset (Fin 3) := {1}; let S₂ : Finset (Fin 3) := {2}
  have h0_emp := corrEntropyApprox_zero_empty
  have h0_0 : corrEntropyApprox 0 S₀ = 0 := corrEntropyApprox_zero_of_fst ⟨0, by decide⟩ (by decide)
  have h0_1 : corrEntropyApprox 0 S₁ = 0 := corrEntropyApprox_zero_of_fst ⟨1, by decide⟩ (by decide)
  have h0_01 : corrEntropyApprox 0 S₀₁ = 0 :=
    corrEntropyApprox_zero_of_fst ⟨0, by decide⟩ (by decide)
  have h0_2 : corrEntropyApprox 0 S₂ = Real.log 2 := corrEntropyApprox_zero_singleton_two
  have h0_02 : corrEntropyApprox 0 S₀₂ = 0 :=
    corrEntropyApprox_zero_of_has_two (by decide) ⟨0, by decide, by decide⟩
  have h0_12 : corrEntropyApprox 0 S₁₂ = 0 :=
    corrEntropyApprox_zero_of_has_two (by decide) ⟨1, by decide, by decide⟩
  have h0_012 : corrEntropyApprox 0 S₀₁₂ = 0 :=
    corrEntropyApprox_zero_of_has_two (by decide) ⟨0, by decide, by decide⟩
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hEv := eventually_Ioo_nhdsGT.and
    ((eventually_sub_pos_nhdsGT
      (((continuous_corrEntropyApprox S₀₁₂).add (continuous_corrEntropyApprox S₂)).sub
        ((continuous_corrEntropyApprox S₀₂).add (continuous_corrEntropyApprox S₁₂)))
      (by simp only [Pi.add_apply, Pi.sub_apply, h0_012, h0_2, h0_02, h0_12]; linarith)).and
    ((eventually_sub_pos_nhdsGT
      (((((continuous_corrEntropyApprox S₀₁₂).add (continuous_corrEntropyApprox ∅)).add
        (continuous_corrEntropyApprox S₂)).add (continuous_corrEntropyApprox S₀₁)).sub
        ((((continuous_corrEntropyApprox S₀₂).add (continuous_corrEntropyApprox S₁)).add
          (continuous_corrEntropyApprox S₁₂)).add (continuous_corrEntropyApprox S₀)))
      (by simp only [Pi.add_apply, Pi.sub_apply, h0_012, h0_emp, h0_2, h0_01, h0_02, h0_1,
        h0_12, h0_0]; linarith)).and
    ((eventually_sub_pos_nhdsGT
      ((((continuous_corrEntropyApprox S₀).add (continuous_corrEntropyApprox S₂)).sub
        (continuous_corrEntropyApprox S₀₂)).sub
        (((continuous_corrEntropyApprox S₀).add (continuous_corrEntropyApprox S₁₂)).sub
          (continuous_corrEntropyApprox S₀₁₂)))
      (by simp only [Pi.add_apply, Pi.sub_apply, h0_0, h0_2, h0_02, h0_12, h0_012]; linarith)).and
    (eventually_sub_pos_nhdsGT
      (((continuous_corrEntropyApprox S₀₁₂).sub (continuous_corrEntropyApprox S₁₂)).sub
        ((continuous_corrEntropyApprox S₀₂).sub (continuous_corrEntropyApprox S₂)))
      (by simp only [Pi.sub_apply, h0_012, h0_12, h0_02, h0_2]; linarith)))))
  obtain ⟨t, ht, hgSub, hgFact, hgDisj, hgOrth⟩ := hEv.exists
  simp only [Pi.add_apply, Pi.sub_apply] at hgSub hgFact hgDisj hgOrth
  have hπ := isFullSupportProbDist_corrCubeDist ht
  have hP := isStochasticMatrix_corrXorMatrix (Set.Ioo_subset_Icc_self ht)
  have hEq := fun U ↦ keepInEntropyRate_corrXorMatrix_eq ht U
  have hU : S₀₂ ∪ S₁₂ = S₀₁₂ := by decide
  have hI : S₀₂ ∩ S₁₂ = S₂ := by decide
  have hNotSub : ¬ TauCeti.IsSubmodular (keepInEntropyRate (corrCubeDist t) (corrXorMatrix t)) := by
    intro hsub; have h := hsub.apply S₀₂ S₁₂
    rw [hU, hI, hEq S₀₁₂, hEq S₂, hEq S₀₂, hEq S₁₂] at h; linarith
  have hNotFact : ¬ TauCeti.IsSubmodular (distToFact (corrCubeDist t) (corrXorMatrix t)) := by
    intro hsub; have h := hsub.apply S₀₂ S₁₂
    rw [hU, hI, distToFact_eq_entropyRate hπ hP S₀₁₂, distToFact_eq_entropyRate hπ hP S₂,
      distToFact_eq_entropyRate hπ hP S₀₂, distToFact_eq_entropyRate hπ hP S₁₂,
      show S₀₁₂ \ S₀₁₂ = ∅ by decide, show S₀₁₂ \ S₂ = S₀₁ by decide,
      show S₀₁₂ \ S₀₂ = S₁ by decide, show S₀₁₂ \ S₁₂ = S₀ by decide,
      hEq S₀₁₂, hEq ∅, hEq S₂, hEq S₀₁, hEq S₀₂, hEq S₁, hEq S₁₂, hEq S₀] at h; linarith
  have he := fun U ↦ subsetDistToIndep_eq_sum_keepInEntropyRate_sub hπ hP U
  have hmod : (∑ i ∈ S₀₂ ∪ S₁₂, keepInEntropyRate (corrCubeDist t) (corrXorMatrix t) {i}) +
      (∑ i ∈ S₀₂ ∩ S₁₂, keepInEntropyRate (corrCubeDist t) (corrXorMatrix t) {i}) =
      (∑ i ∈ S₀₂, keepInEntropyRate (corrCubeDist t) (corrXorMatrix t) {i}) +
      (∑ i ∈ S₁₂, keepInEntropyRate (corrCubeDist t) (corrXorMatrix t) {i}) :=
    Finset.sum_union_inter
  have hNotIndep : ¬ TauCeti.IsSubmodular
      (fun A ↦ -subsetDistToIndep (corrCubeDist t) (corrXorMatrix t) A) := by
    intro hsub; have h := hsub.apply S₀₂ S₁₂
    rw [he (S₀₂ ∪ S₁₂), he (S₀₂ ∩ S₁₂), he S₀₂, he S₁₂, hU, hI,
      hEq S₀₁₂, hEq S₂, hEq S₀₂, hEq S₁₂] at h
    rw [hU, hI] at hmod; linarith
  have hNotIndepCompl : ¬ TauCeti.IsSubmodular
      (fun A ↦ -leaveOutDistToIndep (corrCubeDist t) (corrXorMatrix t) A) := by
    intro hsub; have h := hsub.apply S₁ S₀; simp only [leaveOutDistToIndep_def] at h
    rw [show (Finset.univ : Finset (Fin 3)) \ (S₁ ∪ S₀) = S₂ by decide,
      show (Finset.univ : Finset (Fin 3)) \ (S₁ ∩ S₀) = S₀₁₂ by decide,
      show (Finset.univ : Finset (Fin 3)) \ S₁ = S₀₂ by decide,
      show (Finset.univ : Finset (Fin 3)) \ S₀ = S₁₂ by decide,
      he S₀₁₂, he S₂, he S₀₂, he S₁₂, hEq S₀₁₂, hEq S₂, hEq S₀₂, hEq S₁₂] at h
    rw [hU, hI] at hmod; linarith
  have hDisjLt :
      disjointPairFact (corrCubeDist t) (corrXorMatrix t) S₀ S₁₂ <
        disjointPairFact (corrCubeDist t) (corrXorMatrix t) S₀ S₂ := by
    rw [disjointPairFact_eq_entropyRate hπ hP (by decide : Disjoint S₀ S₁₂),
      disjointPairFact_eq_entropyRate hπ hP (by decide : Disjoint S₀ S₂),
      show S₀ ∪ S₁₂ = S₀₁₂ by decide, show S₀ ∪ S₂ = S₀₂ by decide,
      hEq S₀, hEq S₁₂, hEq S₀₁₂, hEq S₂, hEq S₀₂]; linarith
  have hOrth := corrXorMatrix_not_orthant ht hgOrth
  have hNotKFact1 : ¬ IsOrthantSubmodular
      (kDistToFact (corrCubeDist t) (corrXorMatrix t) (k := 1)) := fun hort ↦ by
    have hsub := isKSubmodular_fin_one_iff.mp
      (isKSubmodular_of_isOrthantSubmodular_of_isPairwiseMonotone hort
        fun _ _ _ hij _ _ ↦ absurd (Subsingleton.elim _ _) hij)
    rw [show kDistToFact (corrCubeDist t) (corrXorMatrix t) (k := 1) ∘
        KSubpartition.finOneOrderIso.symm = distToFact (corrCubeDist t) (corrXorMatrix t) from
        funext (kDistToFact_fin_one _ _)] at hsub
    exact hNotFact hsub
  have hNotKIndepCompl1 : ¬ IsKSupermodular (fun S : KSubpartition 1 (Fin 3) ↦
      kDistToIndep (corrCubeDist t) (corrXorMatrix t)
        ((KSubpartition.finOneOrderIso.symm Finset.univ).complIn S)) := fun hksup ↦ by
    rw [isKSupermodular_def, isKSubmodular_fin_one_iff] at hksup
    have hfun : (fun S : KSubpartition 1 (Fin 3) ↦
        -kDistToIndep (corrCubeDist t) (corrXorMatrix t)
          ((KSubpartition.finOneOrderIso.symm Finset.univ).complIn S)) ∘
        KSubpartition.finOneOrderIso.symm =
        fun A ↦ -leaveOutDistToIndep (corrCubeDist t) (corrXorMatrix t) A := by
      ext A; simp only [Function.comp_apply, leaveOutDistToIndep_def]
      rw [show (KSubpartition.finOneOrderIso.symm (Finset.univ : Finset (Fin 3))).complIn
          (KSubpartition.finOneOrderIso.symm A) =
          KSubpartition.finOneOrderIso.symm (Finset.univ \ A) from by ext i e; simp,
        kDistToIndep_fin_one]
    rw [hfun] at hksup; exact hNotIndepCompl hksup
  exact ⟨t, ht, hπ, hP, corrXorMatrix_pos ht, isStationaryMeasure_corrXorMatrix t,
    hNotSub, hNotFact, hNotIndep, hNotIndepCompl, hDisjLt, hOrth.1, hNotKFact1,
    hOrth.2, hNotKIndepCompl1⟩

/-- Existence of an explicit eight-state everywhere-positive stationary Markov chain on
`CoordSpace (fun _ : Fin 3 ↦ Bool)` (with non-product stationary distribution) simultaneously
refuting the non-product submodularity, supermodularity, monotonicity, and orthant claims. -/
theorem exists_ergodic_stationary_counterexample_nonproduct :
    ∃ (π : CoordSpace (fun _ : Fin 3 ↦ Bool) → ℝ)
      (P : Matrix (CoordSpace fun _ : Fin 3 ↦ Bool) (CoordSpace fun _ : Fin 3 ↦ Bool) ℝ),
      let V₁ : KSubpartition 1 (Fin 3) := KSubpartition.finOneOrderIso.symm Finset.univ
      IsFullSupportProbDist π ∧ IsStochasticMatrix P ∧ (∀ x y, 0 < P x y) ∧
        IsStationaryMeasure P π ∧
        ¬ TauCeti.IsSubmodular (keepInEntropyRate π P) ∧
        ¬ TauCeti.IsSubmodular (distToFact π P) ∧
        ¬ TauCeti.IsSubmodular (fun A ↦ -subsetDistToIndep π P A) ∧
        ¬ TauCeti.IsSubmodular (fun A ↦ -leaveOutDistToIndep π P A) ∧
        disjointPairFact π P ({0} : Finset (Fin 3)) ({1, 2} : Finset (Fin 3)) <
          disjointPairFact π P ({0} : Finset (Fin 3)) ({2} : Finset (Fin 3)) ∧
        ¬ IsOrthantSubmodular (kKeepInEntropyRate π P (k := 2)) ∧
        ¬ IsOrthantSubmodular (kDistToFact π P (k := 1)) ∧
        ¬ IsOrthantSupermodular (kDistToIndep π P (k := 2)) ∧
        ¬ IsKSupermodular (fun S : KSubpartition 1 (Fin 3) ↦ kDistToIndep π P (V₁.complIn S)) := by
  obtain ⟨t, _, hπ, hP, hpos, hstat, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    exists_corrXorMatrix_counterexample
  exact ⟨corrCubeDist t, corrXorMatrix t, hπ, hP, hpos, hstat, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

end NonProductCounterexample

/-! ### 2. Constant `-β` Offset vs. Homogeneous Modular Costs -/

section ConstantOffsetCounterexamples

private lemma coupledFlip_two_one_ergodic :
    let π := uniformBoolCubeDist 2
    let P := coupledFlipMatrix 2 1
    IsFullSupportProbDist π ∧ IsProductProbDist π ∧ IsStochasticMatrix P ∧
      (∀ x y, 0 < P x y) ∧ IsStationaryMeasure P π :=
  ⟨isFullSupportProbDist_uniformBoolCubeDist 2, isProductProbDist_uniformBoolCubeDist 2,
    isStochasticMatrix_coupledFlipMatrix 2 (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1),
    fun x y ↦ by rw [coupledFlipMatrix_apply]; norm_num,
    isStationaryMeasure_coupledFlipMatrix 2 1⟩

private lemma exp_neg_one_lt_half : Real.exp (-1 : ℝ) < 1 / 2 := by
  have hexp : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0); linarith
  rw [Real.exp_neg]
  exact (inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)).mpr (by linarith)

private lemma keepInEntropyRate_coupledFlipMatrix_one (d : ℕ) (S : Finset (Fin d)) :
    keepInEntropyRate (uniformBoolCubeDist d) (coupledFlipMatrix d 1) S =
      (S.card : ℝ) * Real.log 2 := by
  rw [keepInEntropyRate_def, markovEntropyRate_eq_sum_finiteShannonEntropy]
  have hrow : ∀ xS : SubCoordSpace (fun _ : Fin d ↦ Bool) S,
      finiteShannonEntropy (keepInMatrix (uniformBoolCubeDist d) (coupledFlipMatrix d 1) S xS) =
        (S.card : ℝ) * Real.log 2 := fun xS ↦ by
    rw [finiteShannonEntropy_eq_sum_negMulLog]
    have hpt : ∀ yS : SubCoordSpace (fun _ : Fin d ↦ Bool) S,
        keepInMatrix (uniformBoolCubeDist d) (coupledFlipMatrix d 1) S xS yS =
          (1 / 2 : ℝ) ^ S.card := fun yS ↦ by
      rw [keepInMatrix_coupledFlipMatrix_apply]; ring
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe, nsmul_eq_mul, Real.negMulLog, one_div, inv_pow, Real.log_inv,
      Real.log_pow]
    push_cast
    have hcancel : (2 : ℝ) ^ S.card * ((2 : ℝ) ^ S.card)⁻¹ = 1 :=
      mul_inv_cancel₀ (pow_ne_zero S.card (by norm_num : (2 : ℝ) ≠ 0))
    linear_combination ((S.card : ℝ) * Real.log 2) * hcancel
  simp_rw [hrow, ← Finset.sum_mul,
    (isProbDist_marginalDist (isFullSupportProbDist_uniformBoolCubeDist d).isProbDist S).sum_eq_one,
    one_mul]

/-- Constant `-β` offset refutation for `korteVygenMonotonize` on the ergodic uniform product chain
`(uniformBoolCubeDist 2, coupledFlipMatrix 2 1)`: `c ∅ = 2 log 2 > 0`, and with per-element weights
`e ↦ c {e}` and `m = 1`, `distortedGreedySet` returns `∅` with entropy rate `0`, strictly below
`(1 - e^{-1}) g(OPT) - c(OPT)` at `OPT = {0}`. -/
theorem entropyRate_constantOffset_counterexample :
    let π := uniformBoolCubeDist 2
    let P := coupledFlipMatrix 2 1
    let β : ℝ := -∑ _ : Fin 2, Real.log (Fintype.card Bool : ℝ)
    let g : Finset (Fin 2) → ℝ :=
      korteVygenMonotonize (keepInEntropyRate π P) β Finset.univ
    let c : Finset (Fin 2) → ℝ := fun S ↦
      -β + ∑ e ∈ S, (keepInEntropyRate π P (Finset.univ.erase e) -
        keepInEntropyRate π P Finset.univ)
    let S₁ : Finset (Fin 2) := distortedGreedySet g (fun e ↦ c {e}) Finset.univ 1
    let OPT : Finset (Fin 2) := {0}
    IsFullSupportProbDist π ∧ IsProductProbDist π ∧ IsStochasticMatrix P ∧
      (∀ x y, 0 < P x y) ∧ IsStationaryMeasure P π ∧
      β = -∑ _ : Fin 2, Real.log (Fintype.card Bool : ℝ) ∧
      c ∅ = 2 * Real.log 2 ∧ 0 < c ∅ ∧
      OPT.card ≤ 1 ∧ S₁ = ∅ ∧
      keepInEntropyRate π P S₁ < (1 - Real.exp (-1)) * g OPT - c OPT := by
  intro π P β g c S₁ OPT
  obtain ⟨hπ, hprod, hP, hpos, hstat⟩ := coupledFlip_two_one_ergodic
  have hβ : β = -2 * Real.log 2 := by simp [β, Fintype.card_bool]
  have hH_card : ∀ A : Finset (Fin 2), keepInEntropyRate π P A = (A.card : ℝ) * Real.log 2 :=
    keepInEntropyRate_coupledFlipMatrix_one 2
  have hdiff : ∀ e : Fin 2,
      keepInEntropyRate π P (Finset.univ.erase e) - keepInEntropyRate π P Finset.univ =
        -Real.log 2 := fun e ↦ by
    rw [hH_card, hH_card, Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_univ,
      Fintype.card_fin]
    norm_num; ring
  have hc_empty : c ∅ = 2 * Real.log 2 := by simp [c, hβ]
  have hc_sing : ∀ e : Fin 2, c {e} = Real.log 2 := fun e ↦ by
    simp only [c, Finset.sum_singleton, hdiff, hβ]; ring
  have hg_val : ∀ A : Finset (Fin 2), g A = 2 * Real.log 2 := fun A ↦ by
    have hsum : (∑ e ∈ A, (keepInEntropyRate π P (Finset.univ.erase e) -
        keepInEntropyRate π P Finset.univ)) = (A.card : ℝ) * (-Real.log 2) := by
      simp_rw [hdiff, Finset.sum_const, nsmul_eq_mul]
    rw [show g A = keepInEntropyRate π P A - β + ∑ e ∈ A,
      (keepInEntropyRate π P (Finset.univ.erase e) - keepInEntropyRate π P Finset.univ) from
      korteVygenMonotonize_def _ _ _ _, hH_card, hsum, hβ]
    ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hraw : ∀ e : Fin 2, distortedRawGain g (fun x ↦ c {x}) 1 0 ∅ e = -Real.log 2 := fun e ↦ by
    rw [distortedRawGain_def, marginalReturn_def, hg_val, hg_val, hc_sing]; norm_num
  have hS₁ : S₁ = ∅ := by
    change distortedGreedyStep g (fun e ↦ c {e}) Finset.univ 1 0 ∅ = ∅
    have hne : ((Finset.univ : Finset (Fin 2)) \ ∅).Nonempty := ⟨0, by simp⟩
    obtain ⟨e, _, _, _, hstep⟩ :=
      exists_mem_sdiff_distortedGreedyStep g (fun x ↦ c {x}) 1 0 hne
    rw [hstep, hraw e, ite_eq_right_iff.mpr fun h ↦ False.elim (by linarith)]
  have hlt : keepInEntropyRate π P S₁ < (1 - Real.exp (-1)) * g OPT - c OPT := by
    rw [hS₁, hH_card ∅, Finset.card_empty, Nat.cast_zero, zero_mul, hg_val OPT, hc_sing 0]
    have hhalf := exp_neg_one_lt_half; nlinarith
  exact ⟨hπ, hprod, hP, hpos, hstat, rfl, hc_empty, by linarith, by decide, hS₁, hlt⟩

/-- Constant `-β` offset refutation for `orthantMonotonize` and `genDistortedGreedySet` at `k = 1`
and `V = finOneOrderIso.symm Finset.univ` on `(uniformBoolCubeDist 2, coupledFlipMatrix 2 1)`:
`c ⊥ = 2 log 2 > 0`, and at `m = 1` the generalized distorted greedy output is `⊥`, strictly below
`(1 - e^{-1}) g(OPT) - c(OPT)` at `OPT = finOneOrderIso.symm {0}`. -/
theorem genEntropyRate_constantOffset_counterexample :
    let π := uniformBoolCubeDist 2
    let P := coupledFlipMatrix 2 1
    let V : KSubpartition 1 (Fin 2) := KSubpartition.finOneOrderIso.symm Finset.univ
    let β : ℝ := -∑ i : Fin 1, ∑ _ ∈ V.parts i, Real.log (Fintype.card Bool : ℝ)
    let g : KSubpartition 1 (Fin 2) → ℝ := orthantMonotonize (kKeepInEntropyRate π P) V β
    let c : KSubpartition 1 (Fin 2) → ℝ := fun S ↦
      -β + ∑ i : Fin 1, ∑ e ∈ S.parts i,
        (kKeepInEntropyRate π P (V.eraseAt i e) - kKeepInEntropyRate π P V)
    let S₁ : KSubpartition 1 (Fin 2) :=
      genDistortedGreedySet g (fun j e ↦ c ((⊥ : KSubpartition 1 (Fin 2)).assign j e)) V 1
    let OPT : KSubpartition 1 (Fin 2) := KSubpartition.finOneOrderIso.symm {0}
    IsFullSupportProbDist π ∧ IsProductProbDist π ∧ IsStochasticMatrix P ∧
      (∀ x y, 0 < P x y) ∧ IsStationaryMeasure P π ∧
      c ⊥ = 2 * Real.log 2 ∧ 0 < c ⊥ ∧
      OPT ≤ V ∧ OPT.supp.card ≤ 1 ∧ S₁ = ⊥ ∧
      kKeepInEntropyRate π P S₁ < (1 - Real.exp (-1)) * g OPT - c OPT := by
  intro π P V β g c S₁ OPT
  obtain ⟨hπ, hprod, hP, hpos, hstat⟩ := coupledFlip_two_one_ergodic
  have hβ : β = -2 * Real.log 2 := by simp [β, V, Fintype.card_bool]
  have hH_eq : ∀ S : KSubpartition 1 (Fin 2),
      kKeepInEntropyRate π P S = ((S.parts 0).card : ℝ) * Real.log 2 := fun S ↦ by
    rw [kKeepInEntropyRate_eq_sum hπ hP, Fin.sum_univ_one]
    exact keepInEntropyRate_coupledFlipMatrix_one 2 (S.parts 0)
  have hdiff : ∀ (i : Fin 1) (e : Fin 2),
      kKeepInEntropyRate π P (V.eraseAt i e) - kKeepInEntropyRate π P V = -Real.log 2 := by
    intro i e
    rw [Subsingleton.elim i 0, hH_eq, hH_eq, KSubpartition.eraseAt_parts_self]
    simp only [V, KSubpartition.finOneOrderIso_symm_parts, Finset.card_erase_of_mem
      (Finset.mem_univ e), Finset.card_univ, Fintype.card_fin]
    norm_num; ring
  have hc_bot : c ⊥ = 2 * Real.log 2 := by simp [c, hβ]
  have hc_sing : ∀ (j : Fin 1) (e : Fin 2),
      c ((⊥ : KSubpartition 1 (Fin 2)).assign j e) = Real.log 2 := fun j e ↦ by
    rw [Subsingleton.elim j 0]
    have hparts : ((⊥ : KSubpartition 1 (Fin 2)).assign 0 e).parts 0 = {e} := by
      rw [KSubpartition.assign_parts_self, KSubpartition.bot_parts]; rfl
    simp only [c, Fin.sum_univ_one, hparts, Finset.sum_singleton, hdiff, hβ]; ring
  have hg_val : ∀ S : KSubpartition 1 (Fin 2), g S = 2 * Real.log 2 := fun S ↦ by
    have hsum : (∑ e ∈ S.parts 0,
        (kKeepInEntropyRate π P (V.eraseAt 0 e) - kKeepInEntropyRate π P V)) =
        ((S.parts 0).card : ℝ) * (-Real.log 2) := by
      simp_rw [hdiff, Finset.sum_const, nsmul_eq_mul]
    rw [show g S = kKeepInEntropyRate π P S - β + ∑ i : Fin 1, ∑ e ∈ S.parts i,
      (kKeepInEntropyRate π P (V.eraseAt i e) - kKeepInEntropyRate π P V) from
      orthantMonotonize_def _ _ _ _, Fin.sum_univ_one, hH_eq, hsum, hβ]
    ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hraw : ∀ (j : Fin 1) (e : Fin 2),
      genDistortedRawGain g (fun i x ↦ c ((⊥ : KSubpartition 1 (Fin 2)).assign i x)) 1 0 ⊥ j e =
        -Real.log 2 := fun j e ↦ by
    rw [genDistortedRawGain_def, kMarginalGain_def, hg_val, hg_val, hc_sing]; norm_num
  have hS₁ : S₁ = ⊥ := by
    change genDistortedGreedyStep g
      (fun j e ↦ c ((⊥ : KSubpartition 1 (Fin 2)).assign j e)) V 1 0 ⊥ = ⊥
    have hne : (genDistortedCandidates V ⊥).Nonempty := ⟨(0, 0), by simp [V]⟩
    obtain ⟨p, _, _, _, _, hstep⟩ := exists_mem_genDistortedCandidates_eq g
      (fun j e ↦ c ((⊥ : KSubpartition 1 (Fin 2)).assign j e)) 1 0 hne
    rw [hstep, hraw p.1 p.2, ite_eq_right_iff.mpr fun h ↦ False.elim (by linarith)]
  have hOPT_c : c OPT = Real.log 2 := by
    have heq : OPT = (⊥ : KSubpartition 1 (Fin 2)).assign 0 0 := by
      ext j e; rw [Subsingleton.elim j 0]; simp [OPT]
    rw [heq, hc_sing]
  have hlt : kKeepInEntropyRate π P S₁ < (1 - Real.exp (-1)) * g OPT - c OPT := by
    rw [hS₁, kKeepInEntropyRate_bot hπ hP, hg_val OPT, hOPT_c]
    have hhalf := exp_neg_one_lt_half; nlinarith
  exact ⟨hπ, hprod, hP, hpos, hstat, hc_bot, by linarith, fun j ↦ by simp [OPT, V],
    by simp [OPT], hS₁, hlt⟩

private def boolPairEquiv : (CoordSpace fun _ : Fin 2 ↦ Bool) ≃ Bool × Bool where
  toFun x := (x 0, x 1)
  invFun ab i := if i = 0 then ab.1 else ab.2
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv ab := by cases ab; rfl

private lemma keepInMatrix_fin2_singleton_half
    (M : Matrix (CoordSpace fun _ : Fin 2 ↦ Bool) (CoordSpace fun _ : Fin 2 ↦ Bool) ℝ) (i : Fin 2)
    (hsum : ∀ a b : Bool,
      ∑ u : Bool, ∑ v : Bool,
        M (fun k ↦ if k = i then a else u) (fun k ↦ if k = i then b else v) = 1)
    (xS yS : SubCoordSpace (fun _ : Fin 2 ↦ Bool) {i}) :
    keepInMatrix (uniformBoolCubeDist 2) M {i} xS yS = 1 / 2 := by
  let j : Fin 2 := 1 - i
  have hij : j ≠ i := by fin_cases i <;> decide
  let mk : Bool → Bool → CoordSpace (fun _ : Fin 2 ↦ Bool) := fun a u k ↦ if k = i then a else u
  have hfib : ∀ (zS : SubCoordSpace (fun _ : Fin 2 ↦ Bool) {i})
      (F : CoordSpace (fun _ : Fin 2 ↦ Bool) → ℝ),
      (∑ x : CoordSpace (fun _ : Fin 2 ↦ Bool) with ({i} : Finset (Fin 2)).restrict x = zS, F x) =
        ∑ u : Bool, F (mk (zS ⟨i, Finset.mem_singleton_self i⟩) u) := fun zS F ↦ by
    refine Finset.sum_bij (fun x _ ↦ x j) (fun _ _ ↦ Finset.mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ heq ↦ by
        ext k; by_cases hki : k = i
        · subst hki
          exact (congr_fun (Finset.mem_filter.mp hx₁).2 ⟨k, Finset.mem_singleton_self k⟩).trans
            (congr_fun (Finset.mem_filter.mp hx₂).2 ⟨k, Finset.mem_singleton_self k⟩).symm
        · have hkj : k = j := by fin_cases i <;> fin_cases k <;> simp_all [j]
          exact hkj ▸ heq)
      (fun u _ ↦ ⟨mk (zS ⟨i, Finset.mem_singleton_self i⟩) u, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by ext ⟨k, hk⟩; obtain rfl := Finset.mem_singleton.mp hk; simp [mk]⟩,
        by simp [mk, hij]⟩)
      (fun x hx ↦ congrArg F (by
        ext k; by_cases hki : k = i
        · subst hki; simp only [mk, ↓reduceIte]
          exact congr_fun (Finset.mem_filter.mp hx).2 ⟨k, Finset.mem_singleton_self k⟩
        · have hkj : k = j := by fin_cases i <;> fin_cases k <;> simp_all [j]
          subst hkj; simp [mk, hij]))
  rw [keepInMatrix_apply, marginalDist_uniformBoolCubeDist, Finset.card_singleton, pow_one,
    hfib xS]
  simp_rw [hfib yS, uniformBoolCubeDist_apply, ← Finset.mul_sum]
  rw [hsum (xS ⟨i, Finset.mem_singleton_self i⟩) (yS ⟨i, Finset.mem_singleton_self i⟩)]
  norm_num

private lemma keepInEntropyRate_singleton_eq_log_two
    (M : Matrix (CoordSpace fun _ : Fin 2 ↦ Bool) (CoordSpace fun _ : Fin 2 ↦ Bool) ℝ) (i : Fin 2)
    (hconst : ∀ xS yS, keepInMatrix (uniformBoolCubeDist 2) M {i} xS yS = 1 / 2) :
    keepInEntropyRate (uniformBoolCubeDist 2) M {i} = Real.log 2 := by
  rw [keepInEntropyRate_def, markovEntropyRate_eq_sum_finiteShannonEntropy]
  have hrow : ∀ xS : SubCoordSpace (fun _ : Fin 2 ↦ Bool) {i},
      finiteShannonEntropy (keepInMatrix (uniformBoolCubeDist 2) M {i} xS) = Real.log 2 :=
    fun xS ↦ by
      rw [finiteShannonEntropy_eq_sum_negMulLog]
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_coe, Finset.card_singleton, pow_one, nsmul_eq_mul, Real.negMulLog, one_div,
        Real.log_inv]
      ring
  simp_rw [hrow, ← Finset.sum_mul,
    (isProbDist_marginalDist (isFullSupportProbDist_uniformBoolCubeDist 2).isProbDist
      {i}).sum_eq_one, one_mul]

private lemma continuous_markovEntropyRate_fin2
    (M : ℝ → Matrix (CoordSpace fun _ : Fin 2 ↦ Bool) (CoordSpace fun _ : Fin 2 ↦ Bool) ℝ)
    (hM : ∀ x y, Continuous fun t : ℝ ↦ M t x y) :
    Continuous (fun t : ℝ ↦ markovEntropyRate (uniformBoolCubeDist 2) (M t)) := by
  have hfun : (fun t : ℝ ↦ markovEntropyRate (uniformBoolCubeDist 2) (M t)) =
      fun t ↦ ∑ x : CoordSpace (fun _ : Fin 2 ↦ Bool),
        uniformBoolCubeDist 2 x *
          ∑ y : CoordSpace (fun _ : Fin 2 ↦ Bool), Real.negMulLog (M t x y) := by
    ext t; rw [markovEntropyRate_eq_sum_finiteShannonEntropy]
    refine Finset.sum_congr rfl fun x _ ↦ by rw [finiteShannonEntropy_eq_sum_negMulLog]
  rw [hfun]
  exact continuous_finsetSum _ fun x _ ↦ continuous_const.mul
    (continuous_finsetSum _ fun y _ ↦ Real.continuous_negMulLog.comp (hM x y))

/-- Coordinate-swap involution `(x₀, x₁) ↦ (x₁, x₀)` on `CoordSpace (fun _ : Fin 2 ↦ Bool)`. -/
def swapPerm (x : CoordSpace fun _ : Fin 2 ↦ Bool) : CoordSpace fun _ : Fin 2 ↦ Bool :=
  fun i ↦ x (1 - i)

lemma swapPerm_def (x : CoordSpace fun _ : Fin 2 ↦ Bool) : swapPerm x = fun i ↦ x (1 - i) := by rfl
@[simp, grind =] lemma swapPerm_apply_zero (x : CoordSpace fun _ : Fin 2 ↦ Bool) :
    swapPerm x 0 = x 1 := by rfl
@[simp, grind =] lemma swapPerm_apply_one (x : CoordSpace fun _ : Fin 2 ↦ Bool) :
    swapPerm x 1 = x 0 := by rfl
@[simp, grind =] lemma swapPerm_swapPerm (x : CoordSpace fun _ : Fin 2 ↦ Bool) :
    swapPerm (swapPerm x) = x := by ext i; fin_cases i <;> rfl
lemma swapPerm_involutive : Function.Involutive swapPerm := swapPerm_swapPerm

/-- Noisy coordinate-swap transition matrix on `CoordSpace (fun _ : Fin 2 ↦ Bool)`:
$P_\varepsilon(x, y) = (1 - \varepsilon)\mathbf{1}_{y = \mathrm{swap}(x)} + \varepsilon / 4$. -/
noncomputable def noisySwapMatrix (ε : ℝ) :
    Matrix (CoordSpace fun _ : Fin 2 ↦ Bool) (CoordSpace fun _ : Fin 2 ↦ Bool) ℝ :=
  Matrix.of fun x y ↦
    (1 - ε) * (if y = swapPerm x then 1 else 0) + ε * uniformBoolCubeDist 2 y

lemma noisySwapMatrix_def (ε : ℝ) :
    noisySwapMatrix ε = Matrix.of fun x y ↦
      (1 - ε) * (if y = swapPerm x then 1 else 0) + ε * uniformBoolCubeDist 2 y := by rfl

@[simp, grind =] lemma noisySwapMatrix_apply (ε : ℝ) (x y : CoordSpace fun _ : Fin 2 ↦ Bool) :
    noisySwapMatrix ε x y =
      (1 - ε) * (if y = swapPerm x then 1 else 0) + ε * uniformBoolCubeDist 2 y := by rfl

/-- For `ε ∈ (0, 1)`, `noisySwapMatrix ε` has strictly positive entries. -/
theorem noisySwapMatrix_pos {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (x y : CoordSpace fun _ : Fin 2 ↦ Bool) : 0 < noisySwapMatrix ε x y := by
  rw [noisySwapMatrix_apply]
  have h1 : 0 ≤ (1 - ε) * (if y = swapPerm x then (1 : ℝ) else 0) :=
    mul_nonneg (sub_nonneg.mpr hε.2.le) (by split_ifs <;> norm_num)
  linarith [mul_pos hε.1 (uniformBoolCubeDist_pos 2 y)]

/-- For `ε ∈ [0, 1]`, `noisySwapMatrix ε` is row-stochastic. -/
theorem isStochasticMatrix_noisySwapMatrix {ε : ℝ} (hε : ε ∈ Set.Icc 0 1) :
    IsStochasticMatrix (noisySwapMatrix ε) := by
  have hπ := isFullSupportProbDist_uniformBoolCubeDist 2
  simpa only [noisySwapMatrix_def] using
    isStochasticMatrix_involution_mix_local swapPerm hπ.isProbDist.nonneg
      hπ.isProbDist.sum_eq_one hε

/-- `uniformBoolCubeDist 2` is stationary for `noisySwapMatrix ε` for every `ε : ℝ`. -/
theorem isStationaryMeasure_noisySwapMatrix (ε : ℝ) :
    IsStationaryMeasure (noisySwapMatrix ε) (uniformBoolCubeDist 2) := by
  have hπ := isFullSupportProbDist_uniformBoolCubeDist 2
  simpa only [noisySwapMatrix_def] using
    isStationaryMeasure_involution_mix_local swapPerm_involutive (fun _ ↦ rfl)
      hπ.isProbDist.sum_eq_one ε

private lemma keepInMatrix_noisySwapMatrix_singleton (ε : ℝ) (i : Fin 2)
    (xS yS : SubCoordSpace (fun _ : Fin 2 ↦ Bool) {i}) :
    keepInMatrix (uniformBoolCubeDist 2) (noisySwapMatrix ε) {i} xS yS = 1 / 2 :=
  keepInMatrix_fin2_singleton_half (noisySwapMatrix ε) i (fun a b ↦ by
    simp only [Fintype.sum_bool, noisySwapMatrix_apply, uniformBoolCubeDist_apply]
    have heq : ∀ u v : Bool,
        ((fun k : Fin 2 ↦ if k = i then b else v) =
          swapPerm (fun k : Fin 2 ↦ if k = i then a else u)) ↔ b = u ∧ v = a := fun u v ↦ by
      fin_cases i
      · exact ⟨fun h ↦ ⟨by simpa using congr_fun h 0, by simpa using congr_fun h 1⟩,
          fun ⟨h1, h2⟩ ↦ by ext k; fin_cases k <;> simp [h1, h2]⟩
      · exact ⟨fun h ↦ ⟨by simpa using congr_fun h 1, by simpa using congr_fun h 0⟩,
          fun ⟨h1, h2⟩ ↦ by ext k; fin_cases k <;> simp [h1, h2]⟩
    simp only [heq]; cases a <;> cases b <;> norm_num <;> ring) xS yS

private lemma markovEntropyRate_noisySwapMatrix_zero :
    markovEntropyRate (uniformBoolCubeDist 2) (noisySwapMatrix 0) = 0 := by
  rw [markovEntropyRate_eq_sum_finiteShannonEntropy]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  have hrow : finiteShannonEntropy (noisySwapMatrix 0 x) = 0 := by
    rw [finiteShannonEntropy_eq_sum_negMulLog]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [noisySwapMatrix_apply]
    by_cases hy : y = swapPerm x <;> simp [hy, Real.negMulLog_one]
  rw [hrow, mul_zero]

/-- On the ergodic noisy coordinate-swap chain `(uniformBoolCubeDist 2, noisySwapMatrix ε)` for
sufficiently small `ε ∈ (0, 1)`, at `V' = finOneOrderIso.symm {1}` (`supp(V') = {1}`,
`univ \ supp(V') = {0}`), `keepInEntropyRate π P Finset.univ + keepInEntropyRate π P {1}` is
strictly smaller than `disjointPairFact π P {0} {1}`, refuting nonnegativity of `c` under the
literal reading `-\mathrm{supp}(\mathbf{V}) \setminus \{e\} = \{0, 1\}`. -/
theorem exists_noisySwapMatrix_genDistToFact_weight_counterexample :
    ∃ ε ∈ Set.Ioo (0 : ℝ) 1,
      let π := uniformBoolCubeDist 2
      let P := noisySwapMatrix ε
      IsFullSupportProbDist π ∧ IsProductProbDist π ∧ IsStochasticMatrix P ∧
        (∀ x y, 0 < P x y) ∧ IsStationaryMeasure P π ∧
        keepInEntropyRate π P Finset.univ + keepInEntropyRate π P {1} <
          disjointPairFact π P ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2)) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hHcont : Continuous (fun ε : ℝ ↦
      markovEntropyRate (uniformBoolCubeDist 2) (noisySwapMatrix ε)) :=
    continuous_markovEntropyRate_fin2 noisySwapMatrix fun x y ↦ by
      have hpt : (fun ε : ℝ ↦ noisySwapMatrix ε x y) = fun ε ↦
          (1 - ε) * (if y = swapPerm x then 1 else 0) + ε * uniformBoolCubeDist 2 y :=
        funext fun ε ↦ noisySwapMatrix_apply ε x y
      rw [hpt]; fun_prop
  let F : ℝ → ℝ := fun ε ↦
    Real.log 2 - 2 * markovEntropyRate (uniformBoolCubeDist 2) (noisySwapMatrix ε)
  have hFcont : Continuous F := continuous_const.sub (continuous_const.mul hHcont)
  have hF0 : 0 < F 0 := by simp only [F, markovEntropyRate_noisySwapMatrix_zero]; linarith
  obtain ⟨ε, hε, hFpos⟩ := (eventually_Ioo_nhdsGT.and (eventually_sub_pos_nhdsGT hFcont hF0)).exists
  have hπ := isFullSupportProbDist_uniformBoolCubeDist 2
  have hP := isStochasticMatrix_noisySwapMatrix (Set.Ioo_subset_Icc_self hε)
  refine ⟨ε, hε, hπ, isProductProbDist_uniformBoolCubeDist 2, hP, noisySwapMatrix_pos hε,
    isStationaryMeasure_noisySwapMatrix ε, ?_⟩
  rw [disjointPairFact_eq_entropyRate hπ hP (by decide : Disjoint ({0} : Finset (Fin 2)) {1}),
    show ({0} : Finset (Fin 2)) ∪ {1} = Finset.univ by decide,
    keepInEntropyRate_univ hπ (noisySwapMatrix ε),
    keepInEntropyRate_singleton_eq_log_two _ 0 (keepInMatrix_noisySwapMatrix_singleton ε 0),
    keepInEntropyRate_singleton_eq_log_two _ 1 (keepInMatrix_noisySwapMatrix_singleton ε 1)]
  dsimp only [F] at hFpos; linarith

/-- Noisy parity-preserving transition matrix on `CoordSpace (fun _ : Fin 2 ↦ Bool)`:
$P_p(x, y) = \frac{1 - p}{2}\mathbf{1}_{(x_0 == x_1) = (y_0 == y_1)} + \frac{p}{4}$. -/
noncomputable def noisyParityMatrix (p : ℝ) :
    Matrix (CoordSpace fun _ : Fin 2 ↦ Bool) (CoordSpace fun _ : Fin 2 ↦ Bool) ℝ :=
  Matrix.of fun x y ↦
    (1 - p) * (if (x 0 == x 1) = (y 0 == y 1) then (1 / 2 : ℝ) else 0) +
      p * uniformBoolCubeDist 2 y

lemma noisyParityMatrix_def (p : ℝ) :
    noisyParityMatrix p = Matrix.of fun x y ↦
      (1 - p) * (if (x 0 == x 1) = (y 0 == y 1) then (1 / 2 : ℝ) else 0) +
        p * uniformBoolCubeDist 2 y := by rfl

@[simp, grind =] lemma noisyParityMatrix_apply (p : ℝ) (x y : CoordSpace fun _ : Fin 2 ↦ Bool) :
    noisyParityMatrix p x y =
      (1 - p) * (if (x 0 == x 1) = (y 0 == y 1) then (1 / 2 : ℝ) else 0) +
        p * uniformBoolCubeDist 2 y := by rfl

/-- For `p ∈ (0, 1)`, every entry of `noisyParityMatrix p` is strictly positive. -/
theorem noisyParityMatrix_pos {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (x y : CoordSpace fun _ : Fin 2 ↦ Bool) : 0 < noisyParityMatrix p x y := by
  rw [noisyParityMatrix_apply]
  have h1 : 0 ≤ (1 - p) * (if (x 0 == x 1) = (y 0 == y 1) then (1 / 2 : ℝ) else 0) :=
    mul_nonneg (sub_nonneg.mpr hp.2.le) (by split_ifs <;> norm_num)
  linarith [mul_pos hp.1 (uniformBoolCubeDist_pos 2 y)]

private lemma sum_parity_indicator (b : Bool) :
    (∑ y : CoordSpace (fun _ : Fin 2 ↦ Bool),
      if b = (y 0 == y 1) then (1 / 2 : ℝ) else 0) = 1 := by
  rw [← Equiv.sum_comp boolPairEquiv.symm, Fintype.sum_prod_type]
  simp only [boolPairEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_bool]
  cases b <;> norm_num

/-- For `p ∈ [0, 1]`, `noisyParityMatrix p` is row-stochastic. -/
theorem isStochasticMatrix_noisyParityMatrix {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    IsStochasticMatrix (noisyParityMatrix p) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [noisyParityMatrix_apply]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp.2) (by split_ifs <;> norm_num))
      (mul_nonneg hp.1 (uniformBoolCubeDist_pos 2 y).le)
  · simp_rw [noisyParityMatrix_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_parity_indicator, (isFullSupportProbDist_uniformBoolCubeDist 2).isProbDist.sum_eq_one]
    ring

/-- `uniformBoolCubeDist 2` is stationary for `noisyParityMatrix p` for every `p : ℝ`. -/
theorem isStationaryMeasure_noisyParityMatrix (p : ℝ) :
    IsStationaryMeasure (noisyParityMatrix p) (uniformBoolCubeDist 2) := by
  rw [isStationaryMeasure_iff]; ext y
  simp only [vecMul, dotProduct, uniformBoolCubeDist_apply, noisyParityMatrix_apply]
  have hsymm : ∀ x : CoordSpace (fun _ : Fin 2 ↦ Bool),
      (if (x 0 == x 1) = (y 0 == y 1) then (1 / 2 : ℝ) else 0) =
        if (y 0 == y 1) = (x 0 == x 1) then (1 / 2 : ℝ) else 0 := fun _ ↦
    if_congr eq_comm rfl rfl
  simp_rw [hsymm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, sum_parity_indicator]
  have hcard : (∑ _ : CoordSpace (fun _ : Fin 2 ↦ Bool), (1 / 2 : ℝ) ^ 2) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]; norm_num
  rw [hcard]; ring

private lemma keepInMatrix_noisyParityMatrix_singleton (p : ℝ) (i : Fin 2)
    (xS yS : SubCoordSpace (fun _ : Fin 2 ↦ Bool) {i}) :
    keepInMatrix (uniformBoolCubeDist 2) (noisyParityMatrix p) {i} xS yS = 1 / 2 :=
  keepInMatrix_fin2_singleton_half (noisyParityMatrix p) i (fun a b ↦ by
    simp only [Fintype.sum_bool, noisyParityMatrix_apply, uniformBoolCubeDist_apply]
    fin_cases i <;> cases a <;> cases b <;> norm_num <;> ring) xS yS

private lemma markovEntropyRate_noisyParityMatrix_zero :
    markovEntropyRate (uniformBoolCubeDist 2) (noisyParityMatrix 0) = Real.log 2 := by
  rw [markovEntropyRate_eq_sum_finiteShannonEntropy]
  have hrow : ∀ x : CoordSpace (fun _ : Fin 2 ↦ Bool),
      finiteShannonEntropy (noisyParityMatrix 0 x) = Real.log 2 := fun x ↦ by
    rw [finiteShannonEntropy_eq_sum_negMulLog, ← Equiv.sum_comp boolPairEquiv.symm,
      Fintype.sum_prod_type]
    simp only [boolPairEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_bool, noisyParityMatrix_apply,
      sub_zero, one_mul, zero_mul, add_zero]
    cases x 0 == x 1 <;> norm_num [Real.negMulLog] <;> rw [one_div, Real.log_inv] <;> ring
  simp_rw [hrow, ← Finset.sum_mul,
    (isFullSupportProbDist_uniformBoolCubeDist 2).isProbDist.sum_eq_one, one_mul]

/-- Constant `-β` offset refutation for `kDistToFact` on the ergodic
parity-preserving chain `(uniformBoolCubeDist 2, noisyParityMatrix p)` for sufficiently small
`p ∈ (0, 1)`: at `k = 1`, `V = finOneOrderIso.symm {0}`, `m = 1`, and
`β = -(keepInEntropyRate π P Finset.univ + keepInEntropyRate π P {0})`, the generalized distorted
greedy algorithm outputs `⊥` (`kDistToFact π P ⊥ = 0`), strictly below
`(1 - e^{-1}) g(V) - c(V)`. -/
theorem exists_noisyParityMatrix_genDistToFact_counterexample :
    ∃ p ∈ Set.Ioo (0 : ℝ) 1,
      let π := uniformBoolCubeDist 2
      let P := noisyParityMatrix p
      let V : KSubpartition 1 (Fin 2) := KSubpartition.finOneOrderIso.symm {0}
      let β : ℝ := -(keepInEntropyRate π P Finset.univ + keepInEntropyRate π P {0})
      let g : KSubpartition 1 (Fin 2) → ℝ := orthantMonotonize (kDistToFact π P) V β
      let c : KSubpartition 1 (Fin 2) → ℝ := fun S ↦
        -β + ∑ i : Fin 1, ∑ e ∈ S.parts i, (kDistToFact π P (V.eraseAt i e) - kDistToFact π P V)
      let S₁ : KSubpartition 1 (Fin 2) :=
        genDistortedGreedySet g (fun j e ↦ c ((⊥ : KSubpartition 1 (Fin 2)).assign j e)) V 1
      IsFullSupportProbDist π ∧ IsProductProbDist π ∧ IsStochasticMatrix P ∧
        (∀ x y, 0 < P x y) ∧ IsStationaryMeasure P π ∧
        0 < c ⊥ ∧ S₁ = ⊥ ∧ V ≤ V ∧ V.supp.card ≤ 1 ∧
        kDistToFact π P S₁ < (1 - Real.exp (-1)) * g V - c V := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hhalf := exp_neg_one_lt_half
  let H : ℝ → ℝ := fun p ↦ markovEntropyRate (uniformBoolCubeDist 2) (noisyParityMatrix p)
  have hHcont : Continuous H :=
    continuous_markovEntropyRate_fin2 noisyParityMatrix fun x y ↦ by
      have hpt : (fun p : ℝ ↦ noisyParityMatrix p x y) = fun p ↦
          (1 - p) * (if (x 0 == x 1) = (y 0 == y 1) then (1 / 2 : ℝ) else 0) +
            p * uniformBoolCubeDist 2 y :=
        funext fun p ↦ noisyParityMatrix_apply p x y
      rw [hpt]; fun_prop
  have hH0 : H 0 = Real.log 2 := markovEntropyRate_noisyParityMatrix_zero
  let F₁ : ℝ → ℝ := fun p ↦ H p + Real.log 2
  let F₂ : ℝ → ℝ := fun p ↦ 2 * H p - Real.log 2
  let F₃ : ℝ → ℝ := fun p ↦
    (1 - Real.exp (-1)) * (H p + Real.log 2) - (2 * H p - Real.log 2)
  have hF₁cont : Continuous F₁ := hHcont.add continuous_const
  have hF₂cont : Continuous F₂ := (continuous_const.mul hHcont).sub continuous_const
  have hF₃cont : Continuous F₃ := (continuous_const.mul hF₁cont).sub hF₂cont
  have hEv := eventually_Ioo_nhdsGT.and
    ((eventually_sub_pos_nhdsGT hF₁cont (by simp only [F₁, hH0]; linarith)).and
    ((eventually_sub_pos_nhdsGT hF₂cont (by simp only [F₂, hH0]; linarith)).and
    (eventually_sub_pos_nhdsGT hF₃cont (by simp only [F₃, hH0]; nlinarith))))
  obtain ⟨p, hp, hpos₁, hpos₂, hpos₃⟩ := hEv.exists
  have hπ := isFullSupportProbDist_uniformBoolCubeDist 2
  have hP := isStochasticMatrix_noisyParityMatrix (Set.Ioo_subset_Icc_self hp)
  refine ⟨p, hp, ?_⟩
  intro π P V β g c S₁
  have hH_univ : keepInEntropyRate π P Finset.univ = H p := keepInEntropyRate_univ hπ P
  have hH_0 : keepInEntropyRate π P {0} = Real.log 2 :=
    keepInEntropyRate_singleton_eq_log_two _ 0 (keepInMatrix_noisyParityMatrix_singleton p 0)
  have hH_1 : keepInEntropyRate π P {1} = Real.log 2 :=
    keepInEntropyRate_singleton_eq_log_two _ 1 (keepInMatrix_noisyParityMatrix_singleton p 1)
  have hβ : β = -(H p + Real.log 2) := by simp only [β, hH_univ, hH_0]
  have hErase : V.eraseAt 0 0 = ⊥ := by ext j e; rw [Subsingleton.elim j 0]; simp [V]
  have hV_fact : kDistToFact π P V = 2 * Real.log 2 - H p := by
    rw [show V = KSubpartition.finOneOrderIso.symm {0} from rfl, kDistToFact_fin_one,
      distToFact_eq_entropyRate hπ hP, show (Finset.univ : Finset (Fin 2)) \ {0} = {1} by decide,
      hH_0, hH_1]
    dsimp only [H]; ring
  have hBot_fact : kDistToFact π P (⊥ : KSubpartition 1 (Fin 2)) = 0 := kDistToFact_bot hπ hP
  have hc_bot : c ⊥ = H p + Real.log 2 := by simp [c, hβ]
  have hAssign : (⊥ : KSubpartition 1 (Fin 2)).assign 0 0 = V := by
    ext j e; rw [Subsingleton.elim j 0]; simp [V]
  have hc_V : c V = 2 * H p - Real.log 2 := by
    simp only [c, Fin.sum_univ_one, V, KSubpartition.finOneOrderIso_symm_parts,
      Finset.sum_singleton]
    change -β + (kDistToFact π P (V.eraseAt 0 0) - kDistToFact π P V) = _
    rw [hErase, hBot_fact, hV_fact, hβ]; ring
  have hg_bot : g ⊥ = H p + Real.log 2 := by simp [g, orthantMonotonize_def, hBot_fact, hβ]
  have hg_V : g V = H p + Real.log 2 := by
    simp only [g, orthantMonotonize_def, Fin.sum_univ_one, V,
      KSubpartition.finOneOrderIso_symm_parts, Finset.sum_singleton]
    change kDistToFact π P V - β + (kDistToFact π P (V.eraseAt 0 0) - kDistToFact π P V) = _
    rw [hErase, hBot_fact, hβ]; ring
  have hS₁ : S₁ = ⊥ := by
    change genDistortedGreedyStep g
      (fun j e ↦ c ((⊥ : KSubpartition 1 (Fin 2)).assign j e)) V 1 0 ⊥ = ⊥
    have hne : (genDistortedCandidates V ⊥).Nonempty := ⟨(0, 0), by simp [V]⟩
    obtain ⟨q, hq, _, _, _, hstep⟩ := exists_mem_genDistortedCandidates_eq g
      (fun j e ↦ c ((⊥ : KSubpartition 1 (Fin 2)).assign j e)) 1 0 hne
    have hq0 : q.1 = 0 := Subsingleton.elim q.1 0
    have hq2 : q.2 = 0 := by
      have hm := mem_genDistortedCandidates_iff.mp hq
      rw [hq0] at hm; simpa [V] using hm
    rw [hstep, hq0, hq2, genDistortedRawGain_def, kMarginalGain_def, hAssign, hg_V, hg_bot, hc_V]
    have hneg : ¬ (0 : ℝ) < (1 - 1 / ((1 : ℕ) : ℝ)) ^ (1 - (0 + 1)) *
        ((H p + Real.log 2) - (H p + Real.log 2)) - (2 * H p - Real.log 2) := by
      dsimp only [F₂] at hpos₂; norm_num; linarith
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hneg h)]
  have hlt : kDistToFact π P S₁ < (1 - Real.exp (-1)) * g V - c V := by
    rw [hS₁, hBot_fact, hg_V, hc_V]; exact hpos₃
  exact ⟨hπ, isProductProbDist_uniformBoolCubeDist 2, hP, noisyParityMatrix_pos hp,
    isStationaryMeasure_noisyParityMatrix p, by rw [hc_bot]; exact hpos₁, hS₁, le_rfl,
    by simp [V], hlt⟩

end ConstantOffsetCounterexamples

/-! ### 3. Non-Strict `≥` Local Search 2-Cycle on an Ergodic Markov Chain -/

section LocalSearchTwoCycle

/-- On the ergodic product-stationary chain `(uniformBoolCubeDist 2, coupledFlipMatrix 2 1)`,
`f := distToFact π P` is nonnegative, symmetric, and submodular, and vanishes on every subset; in
particular, for every `ε : ℝ` (including `ε > 0`), `{0}` and `∅` satisfy both non-strict
`(1 + ε / 2 ^ 2)` local search update inequalities, forming a non-terminating `{0} ↔ ∅` 2-cycle
under non-strict `≥`. -/
theorem distToFact_nonstrict_localSearch_cycle (ε : ℝ) :
    let π := uniformBoolCubeDist 2
    let P := coupledFlipMatrix 2 1
    let f : Finset (Fin 2) → ℝ := distToFact π P
    IsFullSupportProbDist π ∧ IsProductProbDist π ∧ IsStochasticMatrix P ∧
      (∀ x y, 0 < P x y) ∧ IsStationaryMeasure P π ∧
      TauCeti.IsSubmodular f ∧ IsSymmetricOn f Finset.univ ∧ (∀ A, 0 ≤ f A) ∧
      (({0} : Finset (Fin 2)).erase 0 = ∅ ∧ insert (0 : Fin 2) (∅ : Finset (Fin 2)) = {0}) ∧
      (1 + ε / (2 : ℝ) ^ 2) * f {0} ≤ f (({0} : Finset (Fin 2)).erase 0) ∧
      (1 + ε / (2 : ℝ) ^ 2) * f ∅ ≤ f (insert (0 : Fin 2) ∅) := by
  intro π P f
  obtain ⟨hπ, hprod, hP, hpos, hstat⟩ := coupledFlip_two_one_ergodic
  have hf_zero : ∀ A : Finset (Fin 2), f A = 0 := fun A ↦ by
    change distToFact π P A = 0
    rw [distToFact_eq_entropyRate hπ hP A, ← keepInEntropyRate_univ hπ P,
      keepInEntropyRate_coupledFlipMatrix_one 2, keepInEntropyRate_coupledFlipMatrix_one 2,
      keepInEntropyRate_coupledFlipMatrix_one 2]
    have hnat : A.card + (Finset.univ \ A).card = (Finset.univ : Finset (Fin 2)).card := by
      have hsub : A ⊆ (Finset.univ : Finset (Fin 2)) := Finset.subset_univ A
      have hsdiff : (Finset.univ \ A).card = (Finset.univ : Finset (Fin 2)).card - A.card :=
        Finset.card_sdiff_of_subset hsub
      rw [hsdiff, Nat.add_sub_of_le (Finset.card_le_card hsub)]
    have hcard : (A.card : ℝ) + ((Finset.univ \ A).card : ℝ) =
        ((Finset.univ : Finset (Fin 2)).card : ℝ) := by exact_mod_cast hnat
    linear_combination (Real.log 2) * hcard
  have hsub : TauCeti.IsSubmodular f := isSubmodular_distToFact_of_isProductProbDist hπ hprod hP
  have hsymm : IsSymmetricOn f Finset.univ :=
    isSymmetricOn_iff.mpr fun S _ ↦ distToFact_compl hπ hP S
  refine ⟨hπ, hprod, hP, hpos, hstat, hsub, hsymm, fun A ↦ distToFact_nonneg hπ hP A,
    ⟨by decide, by decide⟩, ?_, ?_⟩
  · rw [hf_zero, hf_zero, mul_zero]
  · rw [hf_zero, hf_zero, mul_zero]

end LocalSearchTwoCycle

end Papers.arxiv_2503_23340
