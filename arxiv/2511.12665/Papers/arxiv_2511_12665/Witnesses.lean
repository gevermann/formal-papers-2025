/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saverio Salzo, "The iterates of FISTA
   converge even under inexact computations and stochastic gradients", arXiv:2511.12665 (v4),
   https://arxiv.org/abs/2511.12665. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2511_12665.Defs
public import Papers.arxiv_2511_12665.DeterministicFISTA
public import Papers.arxiv_2511_12665.ParametersAndPrep
public import Papers.arxiv_2511_12665.StochasticDefs
public import Papers.arxiv_2511_12665.StochasticFISTA
public import Papers.arxiv_2511_12665.StochasticLogRates
public import Papers.arxiv_2511_12665.StochasticRates

import PaperLib.Analysis.Variational.MoreauDecomposition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Non-Vacuity Intended-Domain Witnesses and Sharp Boundary Counterexamples

This module establishes that all hypothesis bundles and main theorems of `arXiv:2511.12665v4`
(Theorem 3.6, Theorem 3.13, Remark 3.14, Corollary 3.15, and Remark 3.16) are jointly consistent
and inhabited on a genuine infinite-dimensional separable real Hilbert space `ℓ²(ℕ, ℝ)` with a
non-trivial composite objective `(f, g)` (`g ≠ 0`, `dom(g) ≠ univ`, `x_0 ∉ dom(g)`), non-zero
stochastic gradient variance `σ = 1 > 0`, and non-zero proximal tolerances `δ_k > 0`:

* `L2Seq`, `l2Seq_not_finiteDimensional`: infinite-dimensionality and separability of `ℓ²(ℕ, ℝ)`.
* `quadObj`, `halfspaceInd`, `isCompositeAssump_l2Seq`: Assumption 1 on `ℓ²(ℕ, ℝ)` with
  minimizer `e_0 ∈ optSet`, non-minimizer `0 ∉ optSet`, and infeasible point `-e_0 ∉ dom(g)`.
* `witness_deterministic_fista`: joint satisfaction of all hypotheses of Theorem 3.6
  (`inexactFISTA_rate`, `inexactFISTA_converge`) starting from `x_0 = -e_0 ∉ dom(g)`.
* `witness_stochastic_fista_polylog`: joint satisfaction of all hypotheses of Theorem 3.13
  (`stochFISTA_rate`, `stochFISTA_converge`), Corollary 3.15 (`stochFISTA_bounded_variance`), and
  Remark 3.16 (`stochFISTA_polylog_critical_half_rate`) with i.i.d. Rademacher noise (`σ = 1 > 0`)
  and critical polynomial-logarithmic stepsize `γ_k = 1 / (k^{3/2} (1 + log k)^{1/2})`.
* `chambolleDossalWeight_one_not_nesterov` and `polylog_denom_zero_at_zero`: sharp boundary
  counterexamples confirming the `2 ≤ a` condition in Remark 3.2(i)
  and the `1 ≤ k` guard in Remark 3.16 (`\eqref{eq:20251126a}`).

## Source correspondence

Read against `Iterates_of_Inexact_FISTA_v4.tex`
(`arXiv:2511.12665v4`, compiled up to `\end{document}` at line 2139):

* Assumption 1: `isCompositeAssump_l2Seq`.
* Theorem 3.6: `witness_deterministic_fista`.
* Theorem 3.13, Corollary 3.15, and Remark 3.16: `witness_stochastic_fista_polylog`.
* Remark 3.2(i) and Remark 3.16 (`\eqref{eq:20251126a}`):
  `chambolleDossalWeight_one_not_nesterov`, `polylog_denom_zero_at_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2511_12665

section Witnesses

/-! ### Infinite-dimensional separable Hilbert space `ℓ²(ℕ, ℝ)` -/

/-- Real sequence Hilbert space `ℓ²(ℕ, ℝ)`. -/
abbrev L2Seq : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-- Borel measurable space on `ℓ²(ℕ, ℝ)`. -/
local instance instMeasurableSpaceL2Seq : MeasurableSpace L2Seq := borel L2Seq

local instance instBorelSpaceL2Seq : BorelSpace L2Seq := ⟨rfl⟩

/-- Standard `n`-th orthonormal basis vector `e_n ∈ ℓ²(ℕ, ℝ)`. -/
def l2BasisVec (n : ℕ) : L2Seq := lp.single 2 n (1 : ℝ)

@[simp]
lemma l2BasisVec_apply_self (n : ℕ) : l2BasisVec n n = 1 := by
  simp [l2BasisVec]

@[simp]
lemma l2BasisVec_apply_of_ne {n m : ℕ} (h : m ≠ n) : l2BasisVec n m = 0 := by
  simp [l2BasisVec, h]

lemma orthonormal_l2BasisVec : Orthonormal ℝ l2BasisVec := by
  rw [orthonormal_iff_ite]
  intro i j
  by_cases hij : i = j
  · subst hij
    simp [l2BasisVec]
  · simp [l2BasisVec, lp.inner_single_left, hij]

/-- `ℓ²(ℕ, ℝ)` is genuinely infinite-dimensional. -/
theorem l2Seq_not_finiteDimensional : ¬ FiniteDimensional ℝ L2Seq := by
  intro hfin
  let n : ℕ := Module.finrank ℝ L2Seq + 1
  have hli : LinearIndependent ℝ (fun i : Fin n ↦ l2BasisVec i) :=
    (orthonormal_l2BasisVec.comp (fun i : Fin n ↦ (i : ℕ)) Fin.val_injective).linearIndependent
  have hcard := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hcard
  omega

/-- `ℓ²(ℕ, ℝ)` is separable (rational finite-support sequences are countable and dense). -/
local instance instSeparableSpaceL2Seq : TopologicalSpace.SeparableSpace L2Seq := by
  let enumRat : List ℚ → L2Seq := fun l ↦
    ∑ i ∈ range l.length, lp.single 2 i ((l.getD i 0 : ℚ) : ℝ)
  refine ⟨range enumRat, countable_range enumRat, fun x ↦ ?_⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hsum : Tendsto (fun N : ℕ ↦ ∑ i ∈ range N, lp.single 2 i (x i)) atTop (𝓝 x) :=
    (lp.hasSum_single ENNReal.ofNat_ne_top x).tendsto_sum_nat
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsum (ε / 2) (half_pos hε)
  have hN_dist : dist (∑ i ∈ range N, lp.single 2 i (x i)) x < ε / 2 := hN N le_rfl
  let η : ℝ := ε / (2 * ((N : ℝ) + 1))
  have hη : 0 < η := by positivity
  have hq : ∀ i : ℕ, ∃ q : ℚ, dist ((q : ℚ) : ℝ) (x i) < η := by
    intro i
    obtain ⟨q, hqi⟩ := Metric.denseRange_iff.mp Rat.denseRange_cast (x i) η hη
    exact ⟨q, by simpa [dist_comm] using hqi⟩
  choose q hq using hq
  let l : List ℚ := List.ofFn (fun i : Fin N ↦ q i)
  refine ⟨enumRat l, ⟨l, rfl⟩, ?_⟩
  have hlen : l.length = N := List.length_ofFn
  have hget : ∀ i ∈ range N, l.getD i 0 = q i := by
    intro i hi
    have hiN : i < N := mem_range.mp hi
    simp [l, hiN]
  have henum : enumRat l = ∑ i ∈ range N, lp.single 2 i ((q i : ℚ) : ℝ) := by
    dsimp [enumRat]
    rw [hlen]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [hget i hi]
  rw [dist_comm]
  calc dist (enumRat l) x
      ≤ dist (enumRat l) (∑ i ∈ range N, lp.single 2 i (x i)) +
          dist (∑ i ∈ range N, lp.single 2 i (x i)) x := dist_triangle _ _ _
    _ < dist (enumRat l) (∑ i ∈ range N, lp.single 2 i (x i)) + ε / 2 := by linarith
    _ < ε / 2 + ε / 2 := by
        refine add_lt_add_left ?_ _
        rw [henum, dist_eq_norm, ← sum_sub_distrib]
        calc ‖∑ i ∈ range N, ((lp.single 2 i ((q i : ℚ) : ℝ) : L2Seq) - lp.single 2 i (x i))‖
            ≤ ∑ i ∈ range N, ‖(lp.single 2 i ((q i : ℚ) : ℝ) : L2Seq) - lp.single 2 i (x i)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _i ∈ range N, η := by
              refine sum_le_sum fun i _ ↦ ?_
              have hdiff_i : (lp.single 2 i ((q i : ℚ) : ℝ) : L2Seq) - lp.single 2 i (x i) =
                  (lp.single 2 i (((q i : ℚ) : ℝ) - x i) : L2Seq) := by
                ext j
                simp only [lp.coeFn_sub, Pi.sub_apply, lp.single_apply, Pi.single_sub]
              exact hdiff_i ▸ (lp.norm_single (E := fun _ : ℕ ↦ ℝ) (p := 2) (by norm_num) i
                (((q i : ℚ) : ℝ) - x i)).le.trans (hq i).le
          _ = (N : ℝ) * η := by simp
          _ < ε / 2 := by
              dsimp [η]
              have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
              rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
              nlinarith
    _ = ε := add_halves ε

/-! ### Non-trivial composite objective `(f, g)` on `ℓ²(ℕ, ℝ)` -/

/-- Smooth `1`-Lipschitz-gradient convex objective `f(x) = (1/2) ‖x - e_0‖^2` on `ℓ²(ℕ, ℝ)`. -/
def quadObj (x : L2Seq) : ℝ := (1 / 2 : ℝ) * ‖x - l2BasisVec 0‖ ^ 2

/-- Proper convex l.s.c. indicator `g(x) = ι_{{x : x_0 ≥ 0}}(x)` on `ℓ²(ℕ, ℝ)`. -/
def halfspaceInd (x : L2Seq) : EReal := if 0 ≤ x 0 then 0 else ⊤

lemma hasFDerivAt_quadObj (x : L2Seq) :
    HasFDerivAt quadObj (innerSL ℝ (x - l2BasisVec 0)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hid : (fun h : L2Seq ↦ quadObj (x + h) - quadObj x -
      innerSL ℝ (x - l2BasisVec 0) h) = fun h : L2Seq ↦ (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
    ext h
    dsimp [quadObj]
    rw [show x + h - l2BasisVec 0 = (x - l2BasisVec 0) + h by abel, norm_add_sq_real]
    ring
  rw [hid, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : L2Seq) (by positivity : 0 < 2 * c)] with h hh
  rw [mem_ball_zero_iff] at hh
  rw [Real.norm_of_nonneg (by positivity)]
  nlinarith [norm_nonneg h]

lemma gradient_quadObj (x : L2Seq) : gradient quadObj x = x - l2BasisVec 0 := by
  rw [gradient, (hasFDerivAt_quadObj x).fderiv]
  apply (InnerProductSpace.toDual ℝ L2Seq).injective
  ext v
  simp

lemma convexOn_quadObj : ConvexOn ℝ univ quadObj := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hid : a • x + b • y - l2BasisVec 0 = a • (x - l2BasisVec 0) + b • (y - l2BasisVec 0) := by
    calc a • x + b • y - l2BasisVec 0
        = a • x + b • y - (1 : ℝ) • l2BasisVec 0 := by rw [one_smul]
      _ = a • x + b • y - (a + b) • l2BasisVec 0 := by rw [hab]
      _ = a • (x - l2BasisVec 0) + b • (y - l2BasisVec 0) := by
          rw [add_smul, smul_sub, smul_sub]; abel
  set u : ℝ := ‖x - l2BasisVec 0‖
  set v : ℝ := ‖y - l2BasisVec 0‖
  have htri : ‖a • x + b • y - l2BasisVec 0‖ ≤ a * u + b * v := by
    rw [hid]
    calc ‖a • (x - l2BasisVec 0) + b • (y - l2BasisVec 0)‖
        ≤ ‖a • (x - l2BasisVec 0)‖ + ‖b • (y - l2BasisVec 0)‖ := norm_add_le _ _
      _ = a * u + b * v := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq1 : ‖a • x + b • y - l2BasisVec 0‖ ^ 2 ≤ (a * u + b * v) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hsq2 : (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
    have hdiff : (a * u ^ 2 + b * v ^ 2) - (a * u + b * v) ^ 2 =
        (a + b) * (a * u ^ 2 + b * v ^ 2) - (a * u + b * v) ^ 2 := by rw [hab, one_mul]
    have hid2 : (a + b) * (a * u ^ 2 + b * v ^ 2) - (a * u + b * v) ^ 2 =
        a * b * (u - v) ^ 2 := by ring
    have hpos : 0 ≤ a * b * (u - v) ^ 2 := by positivity
    linarith
  dsimp [quadObj]
  linarith

lemma hasLipschitzGrad_quadObj : TauCeti.HasLipschitzGrad 1 quadObj (gradient quadObj) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [gradient_quadObj]
    exact hasFDerivAt_quadObj x
  · simp only [one_mul, gradient_quadObj]
    have hid : (x - l2BasisVec 0) - (y - l2BasisVec 0) = x - y := by abel
    rw [hid]

lemma isProper_halfspaceInd : TauCeti.IsProper halfspaceInd := by
  rw [TauCeti.isProper_iff]
  refine ⟨fun x ↦ ?_, ⟨l2BasisVec 0, by simp [halfspaceInd]⟩⟩
  dsimp [halfspaceInd]
  split_ifs <;> simp

lemma convex_epigraph_halfspaceInd : Convex ℝ {p : L2Seq × ℝ | halfspaceInd p.1 ≤ p.2} := by
  have heq : {p : L2Seq × ℝ | halfspaceInd p.1 ≤ p.2} =
      {p : L2Seq × ℝ | 0 ≤ p.1 0 ∧ 0 ≤ p.2} := by
    ext ⟨x, r⟩
    simp only [mem_ofPred_eq, halfspaceInd]
    split_ifs with hx
    · simp [hx]
    · simp [hx]
  rw [heq]
  intro p hp q hq a b ha hb _
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, lp.coeFn_add, Pi.add_apply] at hp hq ⊢
  exact ⟨add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1),
    add_nonneg (mul_nonneg ha hp.2) (mul_nonneg hb hq.2)⟩

lemma lowerSemicontinuous_halfspaceInd : LowerSemicontinuous halfspaceInd := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  have heval : Continuous (fun x : L2Seq ↦ x 0) := by
    refine LipschitzWith.continuous (K := 1) fun u v ↦ ?_
    simp only [ENNReal.coe_one, one_mul, edist_dist, dist_eq_norm, Real.norm_eq_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsum := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (u - v)
    have hsq : |u 0 - v 0| ^ 2 ≤ ‖u - v‖ ^ 2 := by
      have h0 := le_hasSum hsum 0 (fun _ _ ↦ by positivity)
      simpa [Real.norm_eq_abs] using h0
    exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2
  by_cases hy_top : y = ⊤
  · subst hy_top
    have huniv : halfspaceInd ⁻¹' Set.Iic (⊤ : EReal) = Set.univ := by
      ext x; simp
    rw [huniv]
    exact isClosed_univ
  · by_cases hy0 : y < (0 : EReal)
    · have hemp : halfspaceInd ⁻¹' Set.Iic y = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iic, mem_empty_iff_false, iff_false]
        unfold halfspaceInd
        split_ifs with hx
        · exact not_le.mpr hy0
        · exact not_le.mpr (lt_of_lt_of_le hy0 le_top)
      rw [hemp]
      exact isClosed_empty
    · push Not at hy0
      have hpre : halfspaceInd ⁻¹' Set.Iic y = {x : L2Seq | 0 ≤ x 0} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iic, mem_ofPred_eq]
        unfold halfspaceInd
        split_ifs with hx
        · simp [hx, hy0]
        · simp [hx, hy_top]
      rw [hpre]
      exact isClosed_le continuous_const heval

/-- `e_0` is a minimizer of `quadObj + halfspaceInd` with `optVal = 0`, whereas `0 ∉ optSet` and
`-e_0 ∉ dom(halfspaceInd)`. -/
theorem witness_optSet_properties :
    l2BasisVec 0 ∈ optSet quadObj halfspaceInd ∧
      optVal quadObj halfspaceInd = 0 ∧
      (0 : L2Seq) ∉ optSet quadObj halfspaceInd ∧
      halfspaceInd (-l2BasisVec 0) = ⊤ := by
  have he0_val : TauCeti.erealCompositeObj quadObj halfspaceInd (l2BasisVec 0) = 0 := by
    simp [TauCeti.erealCompositeObj_def, quadObj, halfspaceInd]
  have hnonneg : ∀ z : L2Seq, 0 ≤ TauCeti.erealCompositeObj quadObj halfspaceInd z := by
    intro z
    simp only [TauCeti.erealCompositeObj_def, halfspaceInd]
    split_ifs with hz
    · rw [add_zero, EReal.coe_nonneg]
      dsimp [quadObj]
      positivity
    · rw [EReal.coe_add_top]
      exact le_top
  have he0_mem : l2BasisVec 0 ∈ optSet quadObj halfspaceInd := by
    rw [mem_optSet_iff, isMinOn_univ_iff]
    intro z
    rw [he0_val]
    exact hnonneg z
  have hopt_val : optVal quadObj halfspaceInd = 0 := by
    have hiInf : ⨅ z : L2Seq, TauCeti.erealCompositeObj quadObj halfspaceInd z = 0 :=
      le_antisymm ((iInf_le _ (l2BasisVec 0)).trans_eq he0_val) (le_iInf hnonneg)
    rw [optVal_def, hiInf]
    simp
  have hzero_not_mem : (0 : L2Seq) ∉ optSet quadObj halfspaceInd := by
    intro hmem
    have hle : TauCeti.erealCompositeObj quadObj halfspaceInd (0 : L2Seq) ≤
        TauCeti.erealCompositeObj quadObj halfspaceInd (l2BasisVec 0) :=
      (mem_optSet_iff.mp hmem) (mem_univ (l2BasisVec 0))
    rw [he0_val] at hle
    have h0_val : TauCeti.erealCompositeObj quadObj halfspaceInd (0 : L2Seq) =
        ((1 / 2 : ℝ) : EReal) := by
      have hn : ‖l2BasisVec 0‖ = 1 := orthonormal_l2BasisVec.1 0
      simp [TauCeti.erealCompositeObj_def, quadObj, halfspaceInd, hn]
    rw [h0_val] at hle
    have hreal : (1 / 2 : ℝ) ≤ (0 : ℝ) := EReal.coe_le_coe_iff.mp hle
    linarith
  have hneg_top : halfspaceInd (-l2BasisVec 0) = ⊤ := by
    simp [halfspaceInd]
  exact ⟨he0_mem, hopt_val, hzero_not_mem, hneg_top⟩

/-- The composite objective `(quadObj, halfspaceInd)` satisfies `IsCompositeAssump 1` on
`ℓ²(ℕ, ℝ)`. -/
theorem isCompositeAssump_l2Seq : IsCompositeAssump 1 quadObj halfspaceInd := by
  rw [isCompositeAssump_iff]
  exact ⟨zero_lt_one, convexOn_quadObj, hasLipschitzGrad_quadObj, isProper_halfspaceInd,
    convex_epigraph_halfspaceInd, lowerSemicontinuous_halfspaceInd,
    ⟨l2BasisVec 0, witness_optSet_properties.1⟩⟩

/-! ### Exact proximal operator satisfies `IsInexactProx` for every `δ ≥ 0` -/

/-- The exact scaled proximal operator `prox_{γ g}(y)` satisfies `IsInexactProx` for every
`δ ≥ 0` and `γ > 0`. -/
lemma isInexactProx_proximalMap_scaled {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → EReal}
    (hg_p : TauCeti.IsProper g) (hg_c : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hg_l : LowerSemicontinuous g) {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 ≤ δ) (y : H) :
    IsInexactProx (fun w ↦ (γ : EReal) * g w) y
      (TauCeti.proximalMap g (⟨γ, hγ.le⟩ : ℝ≥0) y) δ := by
  let γNN : ℝ≥0 := ⟨γ, hγ.le⟩
  have hγNN : 0 < γNN := hγ
  have hg_top : g (TauCeti.proximalMap g γNN y) ≠ ⊤ :=
    TauCeti.ne_top_of_mem_subdifferential (innerₗ H)
      (TauCeti.smul_sub_proximalMap_mem_subdifferential hg_p hg_c hg_l hγNN y)
  rw [isInexactProx_scaled_iff hg_p hg_c hg_l hγ y _ δ]
  refine ⟨hδ, hg_top, ?_⟩
  have henv := TauCeti.moreauEnvelope_eq_toReal_add_div hg_p hg_c hg_l hγNN y
  have hγNN_coe : (γNN : ℝ) = γ := rfl
  rw [hγNN_coe] at henv
  rw [norm_sub_rev]
  have hnonneg : 0 ≤ δ ^ 2 / (2 * γ) := by positivity
  linarith

/-! ### Joint intended-domain witness for Theorem 3.6 (deterministic inexact FISTA) -/

/-- Recursive deterministic FISTA sequence starting at `-e_0 ∉ dom(halfspaceInd)`. -/
def detWitnessPair : ℕ → L2Seq × L2Seq
  | 0 => (-l2BasisVec 0, -l2BasisVec 0)
  | k + 1 =>
    let p := detWitnessPair k
    let xNext := TauCeti.proximalMap halfspaceInd 1 (p.2 - gradient quadObj p.2)
    let yNext := xNext + ((TauCeti.nesterovWeight k - 1) / TauCeti.nesterovWeight (k + 1)) •
      (xNext - p.1)
    (xNext, yNext)

/-- All hypotheses of `inexactFISTA_rate` and `inexactFISTA_converge` are jointly satisfied on
`ℓ²(ℕ, ℝ)` with `x_0 = -e_0 ∉ dom(g)` and positive tolerances `δ_k = 1 / (k + 1)^3`. -/
theorem witness_deterministic_fista :
    let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1) ^ 3
    let x : ℕ → L2Seq := fun k ↦ (detWitnessPair k).1
    let y : ℕ → L2Seq := fun k ↦ (detWitnessPair k).2
    IsCompositeAssump 1 quadObj halfspaceInd ∧
      halfspaceInd (x 0) = ⊤ ∧
      IsInexactFISTA quadObj halfspaceInd 1 TauCeti.nesterovWeight δ (fun _ ↦ 0) x y ∧
      (1 : ℝ) ≤ 1 / 1 ∧
      Tendsto TauCeti.nesterovWeight atTop atTop ∧
      Summable (fun k ↦ TauCeti.nesterovWeight k * δ k) ∧
      Summable (fun k ↦ TauCeti.nesterovWeight k * ‖(0 : L2Seq)‖) := by
  intro δ x y
  have ht := TauCeti.isNesterovWeightSeq_nesterovWeight
  have hδ_nonneg : ∀ k, 0 ≤ δ k := fun k ↦ by dsimp [δ]; positivity
  have halg : IsInexactFISTA quadObj halfspaceInd 1 TauCeti.nesterovWeight δ (fun _ ↦ 0) x y := by
    rw [isInexactFISTA_iff]
    refine ⟨zero_lt_one, ht, hδ_nonneg, rfl, fun k ↦ ⟨?_, rfl⟩⟩
    have hgrad : y k - (1 : ℝ) • (gradient quadObj (y k) + 0) = y k - gradient quadObj (y k) := by
      rw [add_zero, one_smul]
    rw [hgrad]
    exact isInexactProx_proximalMap_scaled isProper_halfspaceInd convex_epigraph_halfspaceInd
      lowerSemicontinuous_halfspaceInd zero_lt_one (hδ_nonneg k) (y k - gradient quadObj (y k))
  have ht_top : Tendsto TauCeti.nesterovWeight atTop atTop := by
    refine tendsto_atTop_mono TauCeti.half_add_two_le_nesterovWeight ?_
    have heq : (fun k : ℕ ↦ ((k : ℝ) + 2) / 2) = fun k : ℕ ↦ (1 / 2 : ℝ) * (k : ℝ) + 1 := by
      ext k; ring
    rw [heq]
    exact (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : (0 : ℝ) < 1 / 2)).atTop_add
      tendsto_const_nhds
  have htδ_sum : Summable (fun k ↦ TauCeti.nesterovWeight k * δ k) := by
    have hp : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ))) := by
      have hs : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-(2 : ℝ))) := by
        rw [Real.summable_nat_rpow]; norm_num
      exact (summable_nat_add_iff 1).mpr hs
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (ht.nonneg k) (hδ_nonneg k))
      (fun k ↦ ?_) hp
    have htk := isNesterovWeightSeq_le_add_one ht k
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    dsimp [δ]
    calc TauCeti.nesterovWeight k * (1 / ((k : ℝ) + 1) ^ 3)
        ≤ ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1) ^ 3) := by
          have : 1 + (k : ℝ) = (k : ℝ) + 1 := by ring
          rw [this] at htk
          exact mul_le_mul_of_nonneg_right htk (by positivity)
      _ = ((k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) := by
          push_cast
          rw [Real.rpow_neg hk_pos.le]
          norm_num
          field_simp [hk_pos.ne']
  have hb_sum : Summable (fun k ↦ TauCeti.nesterovWeight k * ‖(0 : L2Seq)‖) := by
    simp [summable_zero]
  exact ⟨isCompositeAssump_l2Seq, witness_optSet_properties.2.2.2, halg, by norm_num, ht_top,
    htδ_sum, hb_sum⟩

/-! ### Joint intended-domain witness for Theorem 3.13, Corollary 3.15, and Remark 3.16 -/

/-- Fair Rademacher probability measure on `Bool`. -/
def rademacherMeas : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

instance instIsProbabilityMeasureRademacher : IsProbabilityMeasure rademacherMeas where
  measure_univ := by
    simp only [rademacherMeas, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1

/-- Infinite product sample space `Ω = ℕ → Bool` carrying i.i.d. Rademacher variables. -/
abbrev RademacherSpace : Type := ℕ → Bool

/-- Product probability measure `P` on `RademacherSpace`. -/
def rademacherProdMeas : Measure RademacherSpace :=
  Measure.infinitePi (fun _ : ℕ ↦ rademacherMeas)

/-- Unbiased stochastic gradient oracle `û(y, z) = ∇f(y) ± e_1` with unit variance `σ^2 = 1`. -/
def rademacherOracle (y : L2Seq) (z : Bool) : L2Seq :=
  gradient quadObj y + (if z then (1 : ℝ) else (-1 : ℝ)) • l2BasisVec 1

lemma measurable_rademacherOracle : Measurable (Function.uncurry rademacherOracle) := by
  have hgrad : Measurable (fun p : L2Seq × Bool ↦ gradient quadObj p.1) := by
    have heq : (fun p : L2Seq × Bool ↦ gradient quadObj p.1) =
        fun p ↦ p.1 - l2BasisVec 0 := funext fun p ↦ gradient_quadObj p.1
    rw [heq]
    exact (continuous_fst.sub continuous_const).measurable
  have hnoise : Measurable (fun p : L2Seq × Bool ↦
      (if p.2 then (1 : ℝ) else (-1 : ℝ)) • l2BasisVec 1) := by
    have hs : Measurable (fun b : Bool ↦ (if b then (1 : ℝ) else (-1 : ℝ)) • l2BasisVec 1) :=
      measurable_of_countable _
    exact hs.comp measurable_snd
  exact hgrad.add hnoise

lemma rademacherMeas_real_singleton (b : Bool) : rademacherMeas.real {b} = 1 / 2 := by
  cases b <;>
    simp [rademacherMeas, Measure.real]

lemma rademacherOracle_moments (y : L2Seq) :
    Integrable (fun z ↦ ‖rademacherOracle y z‖ ^ 2) rademacherMeas ∧
      ∫ z, rademacherOracle y z ∂rademacherMeas = gradient quadObj y ∧
      ∫ z, ‖rademacherOracle y z - gradient quadObj y‖ ^ 2 ∂rademacherMeas = 1 ^ 2 := by
  refine ⟨Integrable.of_finite, ?_, ?_⟩
  · rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp only [rademacherMeas_real_singleton, rademacherOracle, Bool.false_eq_true, ↓reduceIte]
    module
  · rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    have hdiff : ∀ b : Bool, rademacherOracle y b - gradient quadObj y =
        (if b then (1 : ℝ) else (-1 : ℝ)) • l2BasisVec 1 := fun b ↦ by
      dsimp [rademacherOracle]; abel
    simp only [rademacherMeas_real_singleton, hdiff, norm_smul, orthonormal_l2BasisVec.1 1,
      mul_one, Real.norm_eq_abs, sq_abs, smul_eq_mul]
    norm_num

/-- All hypotheses of `stochFISTA_rate`, `stochFISTA_converge`, `stochFISTA_bounded_variance`, and
`stochFISTA_polylog_critical_half_rate` are jointly satisfied on `ℓ²(ℕ, ℝ)` with `σ = 1 > 0`,
`x_0 = -e_0 ∉ dom(g)`, and the critical stepsize schedule
`γ_k = 1 / (k^{3/2} (1 + log k)^{1/2})` (`k ≥ 1`). -/
theorem witness_stochastic_fista_polylog :
    let Δ : Set ℝ := Ici 0
    let Γ : Set ℝ := Ioi 0
    let proxOp : ℝ → ℝ → L2Seq → L2Seq := fun _ γ' z ↦
      TauCeti.proximalMap halfspaceInd (Real.toNNReal γ') z
    let γSeq : ℕ → ℝ := fun k ↦
      if k = 0 then 1 else 1 / ((k : ℝ) ^ ((3 : ℝ) / 2) * (1 + Real.log k) ^ ((1 : ℝ) / 2))
    let t : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2) / 2
    let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1) ^ 3
    let ζSeq : ℕ → RademacherSpace → Bool := fun k ω ↦ ω k
    let x := stochFistaX rademacherOracle proxOp γSeq t 1 δ ζSeq (-l2BasisVec 0)
    let y := stochFistaY rademacherOracle proxOp γSeq t 1 δ ζSeq (-l2BasisVec 0)
    IsCompositeAssump 1 quadObj halfspaceInd ∧
      IsStochOracleAssump rademacherMeas quadObj halfspaceInd id rademacherOracle Δ Γ 1 1 0 1 ∧
      IsInexactStochFISTA halfspaceInd rademacherOracle proxOp Δ Γ γSeq t δ 1 ζSeq x y ∧
      (∀ k, γSeq k ≤ 1 / (1 * 1)) ∧
      (∀ k, Measurable (ζSeq k)) ∧
      iIndepFun ζSeq rademacherProdMeas ∧
      (∀ k, IdentDistrib (ζSeq k) id rademacherProdMeas rademacherMeas) := by
  intro Δ Γ proxOp γSeq t δ ζSeq x y
  have hbase : IsStochOracleBase rademacherMeas quadObj halfspaceInd id rademacherOracle Δ Γ := by
    rw [isStochOracleBase_iff]
    refine ⟨measurable_id, measurable_rademacherOracle, fun z ↦ ?_,
      ⟨0, le_rfl⟩, fun _ hd ↦ hd, ⟨1, zero_lt_one⟩, fun _ hg ↦ hg, fun δ' hδ' γ' hγ' ↦ ?_⟩
    · exact ⟨(rademacherOracle_moments z).1, (rademacherOracle_moments z).2.1⟩
    · let γNN : ℝ≥0 := ⟨γ', hγ'.le⟩
      have hγNN : 0 < γNN := hγ'
      have hcoe : Real.toNNReal γ' = γNN := Real.toNNReal_of_nonneg hγ'.le
      refine ⟨proxOp 0 γ', ?_, fun z ↦ ?_⟩
      · exact (TauCeti.lipschitzWith_proximalMap isProper_halfspaceInd convex_epigraph_halfspaceInd
          lowerSemicontinuous_halfspaceInd (Real.toNNReal_pos.2 hγ')).continuous.measurable
      · dsimp [proxOp]
        rw [hcoe]
        exact isInexactProx_proximalMap_scaled isProper_halfspaceInd convex_epigraph_halfspaceInd
          lowerSemicontinuous_halfspaceInd hγ' hδ' z
  have hass : IsStochOracleAssump rademacherMeas quadObj halfspaceInd id
      rademacherOracle Δ Γ 1 1 0 1 :=
    isStochOracleAssump_of_uniform_variance isCompositeAssump_l2Seq hbase zero_le_one
      (fun z ↦ (rademacherOracle_moments z).2.2.le)
  have hγ_pos : ∀ k, 0 < γSeq k := fun k ↦ by
    dsimp [γSeq]
    split_ifs with hk0
    · exact zero_lt_one
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
      have hk_pos : (0 : ℝ) < k := zero_lt_one.trans_le hk1
      have hlog1 : (0 : ℝ) < 1 + Real.log k := by linarith [Real.log_nonneg hk1]
      have := Real.rpow_pos_of_pos hk_pos ((3 : ℝ) / 2)
      have := Real.rpow_pos_of_pos hlog1 ((1 : ℝ) / 2)
      positivity
  have hγ_anti : ∀ k, γSeq (k + 1) ≤ γSeq k := fun k ↦ by
    cases k with
    | zero =>
      simp [γSeq]
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      have hm2 : 1 ≤ m + 2 := Nat.succ_pos (m + 1)
      have hm1_r : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast hm1
      have hm2_r : (1 : ℝ) ≤ (m + 2 : ℕ) := by exact_mod_cast hm2
      have hle_r : ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (m + 1)
      simp only [γSeq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hp1 : ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤ ((m + 2 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow (zero_le_one.trans hm1_r) hle_r (by norm_num)
      have hlog1 : 1 ≤ 1 + Real.log ((m + 1 : ℕ) : ℝ) := by
        linarith [Real.log_nonneg hm1_r]
      have hp2 : (1 + Real.log ((m + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 2) ≤
          (1 + Real.log ((m + 2 : ℕ) : ℝ)) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow (zero_le_one.trans hlog1)
          (by linarith [Real.log_le_log (zero_lt_one.trans_le hm1_r) hle_r]) (by norm_num)
      have hden_pos : 0 < ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) *
          (1 + Real.log ((m + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 2) := by
        have := Real.rpow_pos_of_pos (zero_lt_one.trans_le hm1_r) ((3 : ℝ) / 2)
        have := Real.rpow_pos_of_pos (zero_lt_one.trans_le hlog1) ((1 : ℝ) / 2)
        positivity
      exact div_le_div_of_nonneg_left zero_le_one hden_pos
        (mul_le_mul hp1 hp2 (by positivity) (by positivity))
  have hγ_ub : ∀ k, γSeq k ≤ 1 / (1 * 1) := by
    intro k
    induction k with
    | zero => simp [γSeq]
    | succ m ih => exact (hγ_anti m).trans ih
  have ht : TauCeti.IsNesterovWeightSeq t := by
    have heq : t = TauCeti.chambolleDossalWeight 2 := by
      ext k; rw [TauCeti.chambolleDossalWeight_def]
    rw [heq]
    exact TauCeti.isNesterovWeightSeq_chambolleDossalWeight (a := 2) le_rfl
  have hδ_mem : ∀ k, δ k ∈ Δ := fun k ↦ by
    change 0 ≤ δ k
    dsimp [δ]
    positivity
  have hγ_mem : ∀ k, γSeq k ∈ Γ := fun k ↦ hγ_pos k
  have halg : IsInexactStochFISTA halfspaceInd rademacherOracle proxOp Δ Γ γSeq t δ 1 ζSeq x y :=
    isInexactStochFISTA_stochFista ζSeq (-l2BasisVec 0)
      (fun k ↦ ⟨hγ_pos k, hγ_anti k, hγ_mem k⟩) le_rfl ht hδ_mem (fun δ' hδ' γ' hγ' ↦ ?_)
  · refine ⟨isCompositeAssump_l2Seq, hass, halg, hγ_ub, fun k ↦ measurable_pi_apply k, ?_, ?_⟩
    · exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ rademacherMeas)
        (X := fun _ (b : Bool) ↦ b) (fun _ ↦ measurable_id)
    · intro k
      refine ⟨(measurable_pi_apply k).aemeasurable, aemeasurable_id, ?_⟩
      rw [Measure.map_id]
      exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ rademacherMeas) k
  · let γNN : ℝ≥0 := ⟨γ', hγ'.le⟩
    have hγNN : 0 < γNN := hγ'
    have hcoe : Real.toNNReal γ' = γNN := Real.toNNReal_of_nonneg hγ'.le
    refine ⟨?_, fun z ↦ ?_⟩
    · exact (TauCeti.lipschitzWith_proximalMap isProper_halfspaceInd convex_epigraph_halfspaceInd
        lowerSemicontinuous_halfspaceInd (Real.toNNReal_pos.2 hγ')).continuous.measurable
    · dsimp [proxOp]
      rw [hcoe]
      exact isInexactProx_proximalMap_scaled isProper_halfspaceInd convex_epigraph_halfspaceInd
        lowerSemicontinuous_halfspaceInd hγ' hδ' z

/-! ### Sharp boundary counterexamples -/

/-- For `a = 1 < 2`, the Chambolle–Dossal sequence `t_k = (k + a) / a = k + 1` fails the Nesterov
recurrence `t_{k+1}^2 - t_{k+1} ≤ t_k^2` at `k = 0` (`2^2 - 2 = 2 > 1 = 1^2`), confirming that
`2 ≤ a` is sharp for admissibility of `(k + a) / a`. -/
theorem chambolleDossalWeight_one_not_nesterov :
    ¬ TauCeti.IsNesterovWeightSeq (TauCeti.chambolleDossalWeight 1) := by
  intro ht
  have h0 := ht.sq_sub_le 0
  simp [TauCeti.chambolleDossalWeight_def] at h0
  norm_num at h0

/-- At `k = 0`, the unguarded denominator `k^q (1 + log k)^r` vanishes for every `q > 0`,
confirming that the `1 ≤ k` guard on `γ / (k^q (1 + log k)^r)` is required. -/
theorem polylog_denom_zero_at_zero {q : ℝ} (hq : 0 < q) (r : ℝ) :
    ((0 : ℕ) : ℝ) ^ q * (1 + Real.log ((0 : ℕ) : ℝ)) ^ r = 0 := by
  simp [Real.zero_rpow hq.ne']

end Witnesses

end Papers.arxiv_2511_12665

end
