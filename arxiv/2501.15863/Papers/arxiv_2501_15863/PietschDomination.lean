/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. G. Cabrera-Padilla, A. Jiménez-Vargas,
   A. Keten Çopur, "On p-summability in weighted Banach spaces of holomorphic functions",
   arXiv:2501.15863, https://arxiv.org/abs/2501.15863. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15863.Basic
public import TauCeti.Analysis.Normed.Operator.AbsolutelySumming.Pietsch
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Module.RCLike.Rpow
import TauCeti.Analysis.Normed.Module.WeakDual.Integral
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact
import TauCeti.Topology.ContinuousMap.Compact

/-!
# Pietsch Domination and Factorization through Continuous Function Spaces

Pietsch domination, attainment of the minimal dominating constant, and factorization through
$C(B_{\mathcal{H}_v(U)})$ and $L_p(\mu_0)$ for $p$-summing weighted holomorphic mappings.

## Main declarations

* `Papers.«arxiv-2501.15863».predualBall`: the weak*-compact unit ball
  $B_{\mathcal{H}_v(U)} \subseteq \mathrm{WeakDual}\ \mathbb{C}\ \mathcal{G}_v(U)$.
* `Papers.«arxiv-2501.15863».pietsch_domination_iff`,
  `Papers.«arxiv-2501.15863».exists_pietsch_measure`, and
  `Papers.«arxiv-2501.15863».weightedHolomorphicSummingNorm_eq_sInf_pietsch`: Pietsch
  domination theorem and attainment of $\pi_p^{\mathcal{H}_v}(f)$ for $1 \le p < \infty$.
* `Papers.«arxiv-2501.15863».canonicalContinuousMap`,
  `Papers.«arxiv-2501.15863».dualUnitBall`,
  `Papers.«arxiv-2501.15863».canonicalLinftyEmbedding`,
  `Papers.«arxiv-2501.15863».pietsch_factorization_one_imp_two`,
  `Papers.«arxiv-2501.15863».pietsch_factorization_two_imp_three`, and
  `Papers.«arxiv-2501.15863».pietsch_factorization_norm_sandwich`: factorization through
  $C(B_{\mathcal{H}_v(U)})$ and $L_p(\mu_0)$.

## Source correspondence

Formalizes Sections 1.3 and 1.4 (`arXiv:2501.15863v5`,
`On-p-summability__v2,_March_24_2026_.tex`):
* Theorem 1.6 (`Pietsch`).
* Theorem 1.7 (`Pietsch2`, including the two `\xymatrix` diagrams).
-/

public section

noncomputable section

open Filter Metric MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal
open WeightedHolomorphicFunctions

namespace Papers.arxiv_2501_15863

section DualBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The closed unit ball $B_{\mathcal{H}_v(U)}$ realized in the weak*-dual of $\mathcal{G}_v(U)$,
endowed with the weak* topology (in which it is compact Hausdorff by Banach–Alaoglu). -/
def predualBall {U : Opens E} (v : HolomorphicWeight U) : Type _ :=
  WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ (geometricPredual v)) 1

/-- Weak* subspace topology on `predualBall v`. -/
instance instTopologicalSpacePredualBall {U : Opens E} (v : HolomorphicWeight U) :
    TopologicalSpace (predualBall v) :=
  inferInstanceAs (TopologicalSpace
    (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ (geometricPredual v)) 1))

/-- Hausdorff property of `predualBall v` in the weak* topology. -/
instance instT2SpacePredualBall {U : Opens E} (v : HolomorphicWeight U) :
    T2Space (predualBall v) :=
  inferInstanceAs (T2Space
    (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ (geometricPredual v)) 1))

/-- Banach–Alaoglu compactness of `predualBall v` in the weak* topology. -/
instance instCompactSpacePredualBall {U : Opens E} (v : HolomorphicWeight U) :
    CompactSpace (predualBall v) :=
  inferInstanceAs (CompactSpace
    (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ (geometricPredual v)) 1))

/-- Borel measurable space on `predualBall v`. -/
instance instMeasurableSpacePredualBall {U : Opens E} (v : HolomorphicWeight U) :
    MeasurableSpace (predualBall v) :=
  borel (predualBall v)

/-- Compatibility between the Borel $\sigma$-algebra and the weak* topology on `predualBall v`. -/
instance instBorelSpacePredualBall {U : Opens E} (v : HolomorphicWeight U) :
    BorelSpace (predualBall v) :=
  ⟨rfl⟩

/-- Underlying weak*-dual functional of an element of `predualBall v`. -/
def predualBall.val {U : Opens E} {v : HolomorphicWeight U} (φ : predualBall v) :
    WeakDual ℂ (geometricPredual v) :=
  Subtype.val φ

theorem predualBall.norm_le {U : Opens E} {v : HolomorphicWeight U} (φ : predualBall v) :
    ‖WeakDual.toStrongDual φ.val‖ ≤ 1 :=
  mem_closedBall_zero_iff.1 (Subtype.property φ)

/-- Typed wrapper for `WeakDual.evalRpow 1 p u` on `predualBall v`. -/
def evalRpowPredualBall {U : Opens E} (v : HolomorphicWeight U) (p : ℝ≥0∞)
    (u : geometricPredual v) : C(predualBall v, ℝ) :=
  WeakDual.evalRpow 1 p u

@[simp]
theorem evalRpowPredualBall_apply {U : Opens E} (v : HolomorphicWeight U) (p : ℝ≥0∞)
    (u : geometricPredual v) (φ : predualBall v) :
    evalRpowPredualBall v p u φ = ‖φ.val u‖ ^ p.toReal :=
  WeakDual.evalRpow_apply 1 p u φ

/-- Typed wrapper for `WeakDual.evalClosedBall 1` on `predualBall v`. -/
def evalClosedBallPredualBall {U : Opens E} (v : HolomorphicWeight U) :
    geometricPredual v →L[ℂ] C(predualBall v, ℂ) :=
  WeakDual.evalClosedBall (𝕜 := ℂ) (E := geometricPredual v) 1

@[simp]
theorem evalClosedBallPredualBall_apply_apply {U : Opens E} (v : HolomorphicWeight U)
    (u : geometricPredual v) (φ : predualBall v) :
    evalClosedBallPredualBall v u φ = φ.val u :=
  WeakDual.evalClosedBall_apply_apply 1 u φ

theorem norm_evalClosedBallPredualBall_le {U : Opens E} (v : HolomorphicWeight U) :
    ‖evalClosedBallPredualBall v‖ ≤ 1 :=
  WeakDual.norm_evalClosedBall_le zero_le_one

/-- Identify an element $\varphi \in B_{\mathcal{H}_v(U)}$ with the corresponding weighted
holomorphic function $g_\varphi \in \mathcal{H}_v(U)$ via
$J_v : \mathcal{H}_v(U) \simeq_{\mathrm{li}} \mathcal{G}_v(U)^*$. -/
def predualBallToFunction {U : Opens E} (v : HolomorphicWeight U) (φ : predualBall v) :
    WeightedHolomorphic v ℂ :=
  (predualDualEquiv v).symm (WeakDual.toStrongDual φ.val)

theorem norm_predualBallToFunction_le {U : Opens E} (v : HolomorphicWeight U)
    (φ : predualBall v) : ‖predualBallToFunction v φ‖ ≤ 1 := by
  rw [predualBallToFunction, LinearIsometryEquiv.norm_map]
  exact φ.norm_le

@[simp]
theorem predualBallToFunction_apply {U : Opens E} (v : HolomorphicWeight U)
    (φ : predualBall v) (x : U) :
    predualBallToFunction v φ x = φ.val (canonicalMap v x) := by
  rw [predualBallToFunction, predualDualEquiv_symm_apply]
  rfl

/-- Embed an element $g$ of the closed unit ball of $\mathcal{H}_v(U)$ into `predualBall v`. -/
def functionToPredualBall {U : Opens E} (v : HolomorphicWeight U)
    (g : Metric.closedBall (0 : WeightedHolomorphic v ℂ) 1) : predualBall v :=
  ⟨StrongDual.toWeakDual (predualDualEquiv v g.1), by
    rw [Set.mem_preimage, mem_closedBall_zero_iff]
    change ‖(predualDualEquiv v) g.1‖ ≤ 1
    rw [LinearIsometryEquiv.norm_map]
    exact mem_closedBall_zero_iff.1 g.2⟩

@[simp]
theorem predualBallToFunction_functionToPredualBall {U : Opens E} (v : HolomorphicWeight U)
    (g : Metric.closedBall (0 : WeightedHolomorphic v ℂ) 1) :
    predualBallToFunction v (functionToPredualBall v g) = g.1 :=
  (predualDualEquiv v).symm_apply_apply g.1

end DualBall

section PietschDomination

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Sufficiency of Pietsch domination: if there exist $C \ge 0$ and a probability measure $\mu$
on $B_{\mathcal{H}_v(U)}$ such that
$\|f(x)\| \le C (\int_{B_{\mathcal{H}_v(U)}} |g(x)|^p \, d\mu(g))^{1/p}$ for all $x \in U$
($1 \le p < \infty$), then $f \in \Pi_p^{\mathcal{H}_v}(U, F)$ with
$\pi_p^{\mathcal{H}_v}(f) \le C$. -/
theorem pietsch_domination_of_measure {U : Opens E} {v : HolomorphicWeight U}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {f : WeightedHolomorphic v F} {C : ℝ} (hC : 0 ≤ C)
    (μ : Measure (predualBall v)) [IsProbabilityMeasure μ]
    (hdom : ∀ x : U, ‖f x‖ ≤
      C * (∫ φ : predualBall v, ‖predualBallToFunction v φ x‖ ^ p.toReal ∂μ) ^ (1 / p.toReal)) :
    IsWeightedHolomorphicSumming p f ∧ weightedHolomorphicSummingNorm p f ≤ C := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hp
  have hint : ∀ x : U,
      Integrable (fun φ : predualBall v ↦ ‖φ.val (canonicalMap v x)‖ ^ p.toReal) μ :=
    fun x ↦
      ((evalRpowPredualBall v p (canonicalMap v x)).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _) (μ := μ)).congr
        (Filter.Eventually.of_forall fun φ ↦ evalRpowPredualBall_apply v p _ φ)
  have hbound : ∀ (n : ℕ) (lam : Fin n → ℂ) (x : Fin n → U),
      ‖WithLp.toLp p (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • f (x i))‖ ≤
        C * weightedWeakSup v p lam x := by
    intro n lam x
    let W := weightedWeakSup v p lam x
    have hW : 0 ≤ W := weightedWeakSup_nonneg v p lam x
    have hsum :
        ∑ i : Fin n, ‖(lam i * (v (x i) : ℂ)) • f (x i)‖ ^ p.toReal ≤ (C * W) ^ p.toReal := by
      calc ∑ i : Fin n, ‖(lam i * (v (x i) : ℂ)) • f (x i)‖ ^ p.toReal
          = ∑ i : Fin n, (‖lam i‖ * v (x i)) ^ p.toReal * ‖f (x i)‖ ^ p.toReal := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [norm_smul, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (v.pos (x i)).le,
                Real.mul_rpow (mul_nonneg (_root_.norm_nonneg _) (v.pos (x i)).le)
                  (_root_.norm_nonneg _)]
        _ ≤ ∑ i : Fin n, (‖lam i‖ * v (x i)) ^ p.toReal *
              (C ^ p.toReal * ∫ φ : predualBall v,
                ‖φ.val (canonicalMap v (x i))‖ ^ p.toReal ∂μ) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              refine mul_le_mul_of_nonneg_left ?_
                (Real.rpow_nonneg (mul_nonneg (_root_.norm_nonneg _) (v.pos (x i)).le) _)
              have hi := hdom (x i)
              simp only [predualBallToFunction_apply] at hi
              exact (Real.le_mul_rpow_one_div_iff (_root_.norm_nonneg _) hC
                (integral_nonneg fun _ ↦ by positivity) hq).1 hi
        _ = C ^ p.toReal * ∫ φ : predualBall v,
              ∑ i : Fin n, (‖lam i‖ * v (x i)) ^ p.toReal *
                ‖φ.val (canonicalMap v (x i))‖ ^ p.toReal ∂μ := by
              have hcongr : (∑ i : Fin n, (‖lam i‖ * v (x i)) ^ p.toReal *
                  (C ^ p.toReal * ∫ φ : predualBall v,
                    ‖φ.val (canonicalMap v (x i))‖ ^ p.toReal ∂μ)) =
                  C ^ p.toReal * ∑ i : Fin n, ∫ φ : predualBall v,
                    (‖lam i‖ * v (x i)) ^ p.toReal *
                      ‖φ.val (canonicalMap v (x i))‖ ^ p.toReal ∂μ := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [integral_const_mul]
                ring
              rw [hcongr, integral_finsetSum _ fun i _ ↦ (hint (x i)).const_mul _]
        _ ≤ C ^ p.toReal * ∫ _ : predualBall v, W ^ p.toReal ∂μ := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine integral_mono
                (integrable_finsetSum _ fun i _ ↦ (hint (x i)).const_mul _)
                (integrable_const _) fun φ ↦ ?_
              have hφ_le : ‖WithLp.toLp p (fun i : Fin n ↦
                  (lam i * (v (x i) : ℂ)) • predualBallToFunction v φ (x i))‖ ≤ W :=
                le_weightedWeakSup v p lam x (norm_predualBallToFunction_le v φ)
              have hφ_pow : (∑ i : Fin n, (‖lam i‖ * v (x i)) ^ p.toReal *
                  ‖φ.val (canonicalMap v (x i))‖ ^ p.toReal) =
                  ‖WithLp.toLp p (fun i : Fin n ↦
                    (lam i * (v (x i) : ℂ)) • predualBallToFunction v φ (x i))‖ ^ p.toReal := by
                rw [PiLp.norm_eq_sum hq, one_div,
                  Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hq.ne']
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [PiLp.toLp_apply, norm_smul, norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg (v.pos (x i)).le, predualBallToFunction_apply,
                  Real.mul_rpow (mul_nonneg (_root_.norm_nonneg _) (v.pos (x i)).le)
                    (_root_.norm_nonneg _)]
              rw [hφ_pow]
              exact Real.rpow_le_rpow (_root_.norm_nonneg _) hφ_le hq.le
        _ = (C * W) ^ p.toReal := by
              simp [Real.mul_rpow hC hW]
    rw [PiLp.norm_eq_sum hq, one_div,
      Real.rpow_inv_le_iff_of_pos (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity) hq]
    simpa [PiLp.toLp_apply] using hsum
  exact ⟨isWeightedHolomorphicSumming_of_bound p hC hbound,
    weightedHolomorphicSummingNorm_le p hC hbound⟩

private theorem exists_sum_lt_of_weightedSumming_le {U : Opens E} {v : HolomorphicWeight U}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {f : WeightedHolomorphic v F} {C : ℝ} (hC : 0 ≤ C)
    (hf : IsWeightedHolomorphicSumming p f) (hfC : weightedHolomorphicSummingNorm p f ≤ C)
    (w : U →₀ ℝ) (hw : ∀ x : U, 0 ≤ w x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : predualBall v, ∑ x ∈ w.support,
      w x * (‖f x‖ ^ p.toReal - C ^ p.toReal *
        ‖φ.val (canonicalMap v x)‖ ^ p.toReal) < δ := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hp
  by_contra! hge
  set s := w.support
  set n := s.card
  let e : Fin n ≃ s := (Finset.equivFin s).symm
  let x : Fin n → U := fun i ↦ (e i).1
  let lam : Fin n → ℂ := fun i ↦ ((w (x i) ^ p.toReal⁻¹ / v (x i) : ℝ) : ℂ)
  have hlam_v : ∀ i : Fin n, ‖lam i‖ * v (x i) = w (x i) ^ p.toReal⁻¹ := by
    intro i
    have hwnn : 0 ≤ w (x i) := hw (x i)
    have hvpos := v.pos (x i)
    simp only [lam, Complex.norm_real, Real.norm_of_nonneg
      (div_nonneg (Real.rpow_nonneg hwnn _) hvpos.le)]
    exact div_mul_cancel₀ _ hvpos.ne'
  set A := ∑ z ∈ s, w z * ‖f z‖ ^ p.toReal
  have hA : ‖WithLp.toLp p (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • f (x i))‖ =
      A ^ (1 / p.toReal) := by
    rw [PiLp.norm_eq_sum hq]
    congr 1
    have hterm : ∀ i : Fin n,
        ‖(WithLp.toLp p (fun j : Fin n ↦ (lam j * (v (x j) : ℂ)) • f (x j))).ofLp i‖ ^ p.toReal =
          w (x i) * ‖f (x i)‖ ^ p.toReal := by
      intro i
      simp only [norm_smul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (v.pos (x i)).le, hlam_v i]
      rw [Real.mul_rpow (Real.rpow_nonneg (hw (x i)) _) (_root_.norm_nonneg _),
        Real.rpow_inv_rpow (hw (x i)) hq.ne']
    simp_rw [hterm]
    change (∑ i : Fin n, w (e i).1 * ‖f (e i).1‖ ^ p.toReal) = A
    rw [Equiv.sum_comp e (fun z : s ↦ w z.1 * ‖f z.1‖ ^ p.toReal),
      Finset.sum_coe_sort s (fun z : U ↦ w z * ‖f z‖ ^ p.toReal)]
  have hge' (φ : predualBall v) :
      C ^ p.toReal * ∑ z ∈ s, w z *
        ‖φ.val (canonicalMap v z)‖ ^ p.toReal ≤ A - δ := by
    have := hge φ
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum] at this ⊢
    simp only [mul_left_comm (C ^ p.toReal)]
    linarith
  have hAδ : 0 ≤ A - δ := by
    refine le_trans ?_ (hge' ⟨0, by simp⟩)
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun z _ ↦ mul_nonneg (hw z) (by positivity))
  have hCweak : C * weightedWeakSup v p lam x ≤ (A - δ) ^ (1 / p.toReal) := by
    by_cases hC0 : C = 0
    · rw [hC0, zero_mul]
      exact Real.rpow_nonneg hAδ _
    · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
      rw [← le_div_iff₀' hCpos]
      refine weightedWeakSup_le v p lam x fun g hg ↦ ?_
      rw [le_div_iff₀' hCpos]
      have h := hge' (functionToPredualBall v ⟨g, by rw [mem_closedBall_zero_iff]; exact hg⟩)
      rw [PiLp.norm_eq_sum hq, one_div]
      have hS_nn : 0 ≤ ∑ i : Fin n,
          ‖(WithLp.toLp p (fun j : Fin n ↦ (lam j * (v (x j) : ℂ)) • g (x j))).ofLp i‖ ^ p.toReal :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      calc C * (∑ i : Fin n,
              ‖(WithLp.toLp p (fun j : Fin n ↦
                (lam j * (v (x j) : ℂ)) • g (x j))).ofLp i‖ ^ p.toReal) ^ p.toReal⁻¹
          = (C ^ p.toReal * ∑ i : Fin n,
              ‖(WithLp.toLp p (fun j : Fin n ↦
                (lam j * (v (x j) : ℂ)) • g (x j))).ofLp i‖ ^ p.toReal) ^ p.toReal⁻¹ := by
              rw [Real.mul_rpow (by positivity) hS_nn, Real.rpow_rpow_inv hC hq.ne']
        _ ≤ (A - δ) ^ p.toReal⁻¹ := by
              refine Real.rpow_le_rpow (mul_nonneg (by positivity) hS_nn) ?_ (by positivity)
              calc C ^ p.toReal * ∑ i : Fin n,
                    ‖(WithLp.toLp p (fun j : Fin n ↦
                      (lam j * (v (x j) : ℂ)) • g (x j))).ofLp i‖ ^ p.toReal
                  = C ^ p.toReal * ∑ i : Fin n, w (x i) * ‖g (x i)‖ ^ p.toReal := by
                      congr 1
                      refine Finset.sum_congr rfl fun i _ ↦ ?_
                      simp only [norm_smul, norm_mul, Complex.norm_real,
                        Real.norm_of_nonneg (v.pos (x i)).le, hlam_v i]
                      rw [Real.mul_rpow (Real.rpow_nonneg (hw (x i)) _) (_root_.norm_nonneg _),
                        Real.rpow_inv_rpow (hw (x i)) hq.ne']
                _ = C ^ p.toReal * ∑ z ∈ s, w z * ‖g z‖ ^ p.toReal := by
                      congr 1
                      change (∑ i : Fin n, w (e i).1 * ‖g (e i).1‖ ^ p.toReal) = _
                      rw [Equiv.sum_comp e (fun z : s ↦ w z.1 * ‖g z.1‖ ^ p.toReal),
                        Finset.sum_coe_sort s (fun z : U ↦ w z * ‖g z‖ ^ p.toReal)]
                _ ≤ A - δ := by
                      simpa [predualBallToFunction_apply, functionToPredualBall,
                        predualBall.val] using h
  have hsum : A ^ (1 / p.toReal) ≤ (A - δ) ^ (1 / p.toReal) :=
    calc A ^ (1 / p.toReal)
        = ‖WithLp.toLp p (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • f (x i))‖ := hA.symm
      _ ≤ weightedHolomorphicSummingNorm p f * weightedWeakSup v p lam x :=
          norm_toLp_le_weightedHolomorphicSummingNorm hf lam x
      _ ≤ C * weightedWeakSup v p lam x :=
          mul_le_mul_of_nonneg_right hfC (weightedWeakSup_nonneg v p lam x)
      _ ≤ (A - δ) ^ (1 / p.toReal) := hCweak
  rw [Real.rpow_le_rpow_iff (hAδ.trans (by linarith)) hAδ (by positivity)] at hsum
  linarith

private theorem exists_separating_functional_weighted {U : Opens E} {v : HolomorphicWeight U}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {f : WeightedHolomorphic v F} {C : ℝ} (hC : 0 ≤ C)
    (hf : IsWeightedHolomorphicSumming p f) (hfC : weightedHolomorphicSummingNorm p f ≤ C) :
    ∃ L : StrongDual ℝ C(predualBall v, ℝ), L 1 < 0 ∧ (∀ h, 0 ≤ h → L h ≤ 0) ∧
      ∀ x : U, C ^ p.toReal * L (evalRpowPredualBall v p (canonicalMap v x)) ≤
        ‖f x‖ ^ p.toReal * L 1 := by
  let g : U → C(predualBall v, ℝ) := fun x ↦
    ‖f x‖ ^ p.toReal • 1 - C ^ p.toReal • evalRpowPredualBall v p (canonicalMap v x)
  let Φ : (U →₀ ℝ) →ₗ[ℝ] C(predualBall v, ℝ) := Finsupp.linearCombination ℝ g
  have hΦ (w : U →₀ ℝ) (φ : predualBall v) : Φ w φ = ∑ x ∈ w.support,
      w x * (‖f x‖ ^ p.toReal - C ^ p.toReal *
        ‖φ.val (canonicalMap v x)‖ ^ p.toReal) := by
    simp only [Φ, g, Finsupp.linearCombination_apply, Finsupp.sum, ContinuousMap.coe_sum,
      ContinuousMap.coe_smul, ContinuousMap.sub_apply, ContinuousMap.coe_one, Finset.sum_apply,
      Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, evalRpowPredualBall_apply]
  let Q : Set C(predualBall v, ℝ) := Φ '' Set.Ici 0
  have hdisj : Disjoint {h : C(predualBall v, ℝ) | ∃ δ > 0, ∀ φ, δ ≤ h φ} Q := by
    rw [Set.disjoint_left]
    rintro h ⟨δ, hδ, hhδ⟩ ⟨w, hw, rfl⟩
    obtain ⟨φ, hφ⟩ := exists_sum_lt_of_weightedSumming_le hp hC hf hfC w (Finsupp.le_def.1 hw) hδ
    exact (hhδ φ).not_gt (hΦ w φ ▸ hφ)
  obtain ⟨L, u, hLP, hLQ⟩ := geometric_hahn_banach_open ContinuousMap.convex_uniformlyPositive
    ContinuousMap.isOpen_uniformlyPositive ((convex_Ici 0).linear_image Φ) hdisj
  have hu : u ≤ 0 := (hLQ 0 ⟨0, Set.self_mem_Ici, map_zero Φ⟩).trans_eq (map_zero L)
  refine ⟨L, (hLP 1 ⟨1, one_pos, fun _ ↦ le_rfl⟩).trans_le hu,
    fun h hh ↦ L.toLinearMap.apply_nonpos_of_forall_uniformlyPositive_lt hLP hh, fun x ↦ ?_⟩
  have hgx : 0 ≤ L (Φ (Finsupp.single x 1)) := by
    by_contra! hneg
    obtain ⟨n, hn⟩ := exists_nat_gt (u / L (Φ (Finsupp.single x 1)))
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hw_nonneg : (0 : U →₀ ℝ) ≤ ((n : ℝ) + 1) • Finsupp.single x 1 :=
      smul_nonneg hn_pos.le (Finsupp.single_nonneg.2 zero_le_one)
    have h1 := hLQ _ ⟨_, hw_nonneg, rfl⟩
    rw [map_smul, map_smul, smul_eq_mul] at h1
    have hdiv : u / L (Φ (Finsupp.single x 1)) < (n : ℝ) + 1 := hn.trans (lt_add_one _)
    have hmul := (div_lt_iff_of_neg hneg).1 hdiv
    linarith
  simpa only [Φ, g, Finsupp.linearCombination_single, one_smul, map_sub, map_smul,
    smul_eq_mul, sub_nonneg] using hgx

/-- Necessity of Pietsch domination: if $f \in \Pi_p^{\mathcal{H}_v}(U, F)$ with
$\pi_p^{\mathcal{H}_v}(f) \le C$ ($1 \le p < \infty$), there exists a regular Borel probability
measure $\mu$ on $B_{\mathcal{H}_v(U)}$ dominating $f$ with constant $C$. -/
theorem exists_pietsch_measure_of_norm_le {U : Opens E} {v : HolomorphicWeight U}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {f : WeightedHolomorphic v F} {C : ℝ} (hC : 0 ≤ C)
    (hf : IsWeightedHolomorphicSumming p f) (hfC : weightedHolomorphicSummingNorm p f ≤ C) :
    ∃ μ : Measure (predualBall v), IsProbabilityMeasure μ ∧ μ.Regular ∧
      ∀ x : U, ‖f x‖ ≤ C *
        (∫ φ : predualBall v, ‖predualBallToFunction v φ x‖ ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hp
  obtain ⟨L, hL1, hLpos, hLx⟩ := exists_separating_functional_weighted hp hC hf hfC
  obtain ⟨μ, hμ, hreg, hμL⟩ := (-L.toLinearMap).exists_isProbabilityMeasure_integral_eq_div
    (neg_pos.2 hL1) fun h hh ↦ neg_nonneg.2 (hLpos h hh)
  refine ⟨μ, hμ, hreg, fun x ↦ ?_⟩
  have hI : ∫ φ : predualBall v, ‖φ.val (canonicalMap v x)‖ ^ p.toReal ∂μ =
      L (evalRpowPredualBall v p (canonicalMap v x)) / L 1 := by
    have hμx := hμL (evalRpowPredualBall v p (canonicalMap v x))
    simpa only [evalRpowPredualBall_apply, LinearMap.neg_apply, ContinuousLinearMap.coe_coe,
      neg_div_neg_eq] using hμx
  simp only [predualBallToFunction_apply]
  rw [Real.le_mul_rpow_one_div_iff (_root_.norm_nonneg _) hC
    (integral_nonneg fun _ ↦ by positivity) hq, hI, mul_div_assoc', le_div_iff_of_neg hL1]
  exact hLx x

/-- Pietsch domination equivalence for $p$-summing weighted holomorphic mappings
($1 \le p < \infty$). -/
theorem pietsch_domination_iff {U : Opens E} {v : HolomorphicWeight U}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (f : WeightedHolomorphic v F) {C : ℝ} (hC : 0 ≤ C) :
    (IsWeightedHolomorphicSumming p f ∧ weightedHolomorphicSummingNorm p f ≤ C) ↔
      ∃ μ : Measure (predualBall v), IsProbabilityMeasure μ ∧ μ.Regular ∧
        ∀ x : U, ‖f x‖ ≤
          C * (∫ φ : predualBall v,
            ‖predualBallToFunction v φ x‖ ^ p.toReal ∂μ) ^ (1 / p.toReal) :=
  ⟨fun ⟨hf, hfC⟩ ↦ exists_pietsch_measure_of_norm_le hp hC hf hfC,
   fun ⟨μ, _, _, hdom⟩ ↦ pietsch_domination_of_measure hp hC μ hdom⟩

/-- Attainment of Pietsch domination: every $f \in \Pi_p^{\mathcal{H}_v}(U, F)$
($1 \le p < \infty$) admits a regular Borel probability measure $\mu_0$ on $B_{\mathcal{H}_v(U)}$
attaining the constant $C = \pi_p^{\mathcal{H}_v}(f)$. -/
theorem exists_pietsch_measure {U : Opens E} {v : HolomorphicWeight U}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {f : WeightedHolomorphic v F} (hf : IsWeightedHolomorphicSumming p f) :
    ∃ μ₀ : Measure (predualBall v), IsProbabilityMeasure μ₀ ∧ μ₀.Regular ∧
      ∀ x : U, ‖f x‖ ≤
        weightedHolomorphicSummingNorm p f *
          (∫ φ : predualBall v, ‖predualBallToFunction v φ x‖ ^ p.toReal ∂μ₀) ^ (1 / p.toReal) :=
  exists_pietsch_measure_of_norm_le hp (weightedHolomorphicSummingNorm_nonneg p f) hf le_rfl

/-- Infimum characterization: for any $f \in \Pi_p^{\mathcal{H}_v}(U, F)$ ($1 \le p < \infty$),
$\pi_p^{\mathcal{H}_v}(f)$ equals the infimum of all constants $C \ge 0$ witnessing Pietsch
domination. -/
theorem weightedHolomorphicSummingNorm_eq_sInf_pietsch {U : Opens E} {v : HolomorphicWeight U}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {f : WeightedHolomorphic v F} (hf : IsWeightedHolomorphicSumming p f) :
    weightedHolomorphicSummingNorm p f =
      sInf {C : ℝ | 0 ≤ C ∧ ∃ μ : Measure (predualBall v), IsProbabilityMeasure μ ∧
        μ.Regular ∧ ∀ x : U, ‖f x‖ ≤
          C * (∫ φ : predualBall v,
            ‖predualBallToFunction v φ x‖ ^ p.toReal ∂μ) ^ (1 / p.toReal)} := by
  refine le_antisymm ?_ ?_
  · obtain ⟨μ₀, hμ₀_prob, hμ₀_reg, hμ₀_dom⟩ := exists_pietsch_measure hp hf
    refine le_csInf ⟨weightedHolomorphicSummingNorm p f,
        weightedHolomorphicSummingNorm_nonneg p f, μ₀, hμ₀_prob, hμ₀_reg, hμ₀_dom⟩ ?_
    rintro C ⟨hC, μ, hμ_prob, hμ_reg, hdom⟩
    exact ((pietsch_domination_iff hp f hC).2 ⟨μ, hμ_prob, hμ_reg, hdom⟩).2
  · obtain ⟨μ₀, hμ₀_prob, hμ₀_reg, hμ₀_dom⟩ := exists_pietsch_measure hp hf
    exact csInf_le ⟨0, fun _ hC ↦ hC.1⟩
      ⟨weightedHolomorphicSummingNorm_nonneg p f, μ₀, hμ₀_prob, hμ₀_reg, hμ₀_dom⟩

end PietschDomination

section PietschFactorization

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The canonical evaluation mapping $\iota_U : U \to C(B_{\mathcal{H}_v(U)}, \mathbb{C})$ given by
$\iota_U(x)(\varphi) = \varphi(\Delta_v(x)) = g_\varphi(x)$. -/
def canonicalContinuousMap {U : Opens E} (v : HolomorphicWeight U) :
    WeightedHolomorphic v C(predualBall v, ℂ) :=
  postcomp (evalClosedBallPredualBall v) (canonicalMap v)

@[simp]
theorem canonicalContinuousMap_apply_apply {U : Opens E} (v : HolomorphicWeight U)
    (x : U) (φ : predualBall v) :
    canonicalContinuousMap v x φ = predualBallToFunction v φ x := by
  rw [canonicalContinuousMap, postcomp_apply, evalClosedBallPredualBall_apply_apply,
    predualBallToFunction_apply]

theorem norm_canonicalContinuousMap_le {U : Opens E} (v : HolomorphicWeight U) :
    ‖canonicalContinuousMap v‖ ≤ 1 := by
  calc ‖canonicalContinuousMap v‖
      ≤ ‖evalClosedBallPredualBall v‖ * ‖canonicalMap v‖ :=
        norm_postcomp_apply_le _ _
    _ ≤ 1 * 1 :=
        mul_le_mul (norm_evalClosedBallPredualBall_le v) (norm_canonicalMap_le v)
          (canonicalMap v).norm_nonneg zero_le_one
    _ = 1 := one_mul 1

variable (F) in
/-- The closed unit ball $B_{F^*}$ of the continuous dual $F^*$. -/
def dualUnitBall : Type _ :=
  Metric.closedBall (0 : StrongDual ℂ F) 1

/-- Underlying continuous linear functional of an element of `dualUnitBall F`. -/
def dualUnitBall.val (yStar : dualUnitBall F) : StrongDual ℂ F :=
  Subtype.val yStar

theorem dualUnitBall.norm_le (yStar : dualUnitBall F) : ‖yStar.val‖ ≤ 1 :=
  mem_closedBall_zero_iff.1 (Subtype.property yStar)

variable (F) in
/-- The canonical isometric linear embedding $\kappa_F : F \to_{\mathrm{li}} \ell_\infty(B_{F^*})$
defined by $\kappa_F(y)(y^*) = y^*(y)$. -/
def canonicalLinftyEmbedding :
    F →ₗᵢ[ℂ] lp (fun _ : dualUnitBall F ↦ ℂ) ∞ where
  toFun y := ⟨fun yStar ↦ yStar.val y, memℓp_infty_iff.2 ⟨‖y‖, by
    rintro _ ⟨yStar, rfl⟩
    exact (yStar.val.le_opNorm y).trans
      (mul_le_of_le_one_left (_root_.norm_nonneg y) yStar.norm_le)⟩⟩
  map_add' y₁ y₂ := by
    ext yStar
    rw [lp.coeFn_add, Pi.add_apply]
    exact map_add yStar.val y₁ y₂
  map_smul' c y := by
    ext yStar
    rw [lp.coeFn_smul, Pi.smul_apply]
    exact map_smul yStar.val c y
  norm_map' y := by
    refine le_antisymm ?_ ?_
    · refine lp.norm_le_of_forall_le (_root_.norm_nonneg y) fun yStar ↦ ?_
      exact (yStar.val.le_opNorm y).trans
        (mul_le_of_le_one_left (_root_.norm_nonneg y) yStar.norm_le)
    · by_cases hy : y = 0
      · simp [hy]
      · obtain ⟨yStar, hyStar_norm, hyStar_apply⟩ :=
          exists_dual_vector ℂ y (norm_ne_zero_iff.2 hy)
        let u : dualUnitBall F := ⟨yStar, by rw [mem_closedBall_zero_iff]; exact hyStar_norm.le⟩
        have hle := lp.norm_apply_le_norm ENNReal.top_ne_zero
          (⟨fun z : dualUnitBall F ↦ z.val y, memℓp_infty_iff.2 ⟨‖y‖, by
            rintro _ ⟨z, rfl⟩
            exact (z.val.le_opNorm y).trans
              (mul_le_of_le_one_left (_root_.norm_nonneg y) z.norm_le)⟩⟩ :
            lp (fun _ : dualUnitBall F ↦ ℂ) ∞) u
        simpa [u, hyStar_apply, dualUnitBall.val] using hle

@[simp]
theorem canonicalLinftyEmbedding_apply (y : F) (yStar : dualUnitBall F) :
    canonicalLinftyEmbedding F y yStar = yStar.val y := by
  simp [canonicalLinftyEmbedding]

/-- Factorization implication $(i) \Rightarrow (ii)$: if
$\kappa_F \circ f = S_0 \circ j_p \circ h_0$ for some
$h_0 \in \mathcal{H}_v(U, C(B_{\mathcal{H}_v(U)}))$, $\mu_0 \in \mathcal{P}(B_{\mathcal{H}_v(U)})$,
and $S_0 \in \mathcal{L}(L_p(\mu_0), \ell_\infty(B_{F^*}))$, then
$f \in \Pi_p^{\mathcal{H}_v}(U, F)$ with $\pi_p^{\mathcal{H}_v}(f) \le \|S_0\| \|h_0\|_v$. -/
theorem pietsch_factorization_one_imp_two
    {U : Opens E} {v : HolomorphicWeight U}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (f : WeightedHolomorphic v F)
    (h₀ : WeightedHolomorphic v C(predualBall v, ℂ))
    (μ₀ : Measure (predualBall v)) [IsProbabilityMeasure μ₀]
    (S₀ : Lp ℂ p μ₀ →L[ℂ] lp (fun _ : dualUnitBall F ↦ ℂ) ∞)
    (hfac : postcomp (canonicalLinftyEmbedding F).toContinuousLinearMap f =
      postcomp (S₀.comp (ContinuousMap.toLp p μ₀ ℂ)) h₀) :
    IsWeightedHolomorphicSumming p f ∧
      weightedHolomorphicSummingNorm p f ≤ ‖S₀‖ * ‖h₀‖ := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hp
  have hp0 : p ≠ 0 := (one_pos.trans_le Fact.out).ne'
  have hmem : ∀ i : U, MemLp (fun φ : predualBall v ↦ h₀ i φ) p μ₀ := fun i ↦
    MemLp.of_bound (h₀ i).continuous.aestronglyMeasurable ‖h₀ i‖
      (Filter.Eventually.of_forall fun φ ↦ ContinuousMap.norm_coe_le_norm (h₀ i) φ)
  have hbound : ∀ (n : ℕ) (lam : Fin n → ℂ) (x : Fin n → U),
      ‖WithLp.toLp p (fun i : Fin n ↦
        (lam i * (v (x i) : ℂ)) • (S₀ (ContinuousMap.toLp p μ₀ ℂ (h₀ (x i)))))‖ ≤
        (‖S₀‖ * ‖h₀‖) * weightedWeakSup v p lam x := by
    intro n lam x
    let W := weightedWeakSup v p lam x
    have hW : 0 ≤ W := weightedWeakSup_nonneg v p lam x
    have hint : ∀ i : Fin n,
        Integrable (fun φ : predualBall v ↦ ‖h₀ (x i) φ‖ ^ p.toReal) μ₀ := fun i ↦ by
      simpa using (hmem (x i)).integrable_norm_rpow hp0 hp
    have hsum :
        ∑ i : Fin n, ‖(lam i * (v (x i) : ℂ)) •
          (S₀ (ContinuousMap.toLp p μ₀ ℂ (h₀ (x i))))‖ ^ p.toReal ≤
          (‖S₀‖ * ‖h₀‖ * W) ^ p.toReal := by
      calc ∑ i : Fin n, ‖(lam i * (v (x i) : ℂ)) •
              (S₀ (ContinuousMap.toLp p μ₀ ℂ (h₀ (x i))))‖ ^ p.toReal
          ≤ ∑ i : Fin n, (‖lam i‖ * v (x i)) ^ p.toReal *
              (‖S₀‖ ^ p.toReal * ∫ φ : predualBall v, ‖h₀ (x i) φ‖ ^ p.toReal ∂μ₀) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [norm_smul, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (v.pos (x i)).le,
                Real.mul_rpow (mul_nonneg (_root_.norm_nonneg _) (v.pos (x i)).le)
                  (_root_.norm_nonneg _)]
              refine mul_le_mul_of_nonneg_left ?_
                (Real.rpow_nonneg (mul_nonneg (_root_.norm_nonneg _) (v.pos (x i)).le) _)
              have hLp_norm : ‖ContinuousMap.toLp p μ₀ ℂ (h₀ (x i))‖ =
                  (∫ φ : predualBall v, ‖h₀ (x i) φ‖ ^ p.toReal ∂μ₀) ^ (1 / p.toReal) := by
                have hpow_nn :
                    0 ≤ (∫ φ : predualBall v, ‖h₀ (x i) φ‖ ^ p.toReal ∂μ₀) ^ p.toReal⁻¹ :=
                  Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _
                rw [Lp.norm_def, eLpNorm_congr_ae (ContinuousMap.coeFn_toLp μ₀ (h₀ (x i))),
                  (hmem (x i)).eLpNorm_eq_integral_rpow_norm hp0 hp,
                  ENNReal.toReal_ofReal hpow_nn, one_div]
              have hS_le : ‖S₀ (ContinuousMap.toLp p μ₀ ℂ (h₀ (x i)))‖ ≤
                  ‖S₀‖ * (∫ φ : predualBall v, ‖h₀ (x i) φ‖ ^ p.toReal ∂μ₀) ^ (1 / p.toReal) :=
                (S₀.le_opNorm _).trans_eq (by rw [hLp_norm])
              exact (Real.le_mul_rpow_one_div_iff (_root_.norm_nonneg _) (_root_.norm_nonneg S₀)
                (integral_nonneg fun _ ↦ by positivity) hq).1 hS_le
        _ = ‖S₀‖ ^ p.toReal * ∫ φ : predualBall v,
              ∑ i : Fin n, (‖lam i‖ * v (x i)) ^ p.toReal * ‖h₀ (x i) φ‖ ^ p.toReal ∂μ₀ := by
              have hcongr : (∑ i : Fin n, (‖lam i‖ * v (x i)) ^ p.toReal *
                  (‖S₀‖ ^ p.toReal * ∫ φ : predualBall v, ‖h₀ (x i) φ‖ ^ p.toReal ∂μ₀)) =
                  ‖S₀‖ ^ p.toReal * ∑ i : Fin n, ∫ φ : predualBall v,
                    (‖lam i‖ * v (x i)) ^ p.toReal * ‖h₀ (x i) φ‖ ^ p.toReal ∂μ₀ := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [integral_const_mul]
                ring
              rw [hcongr, integral_finsetSum _ fun i _ ↦ (hint i).const_mul _]
        _ ≤ ‖S₀‖ ^ p.toReal * ∫ _ : predualBall v, (‖h₀‖ * W) ^ p.toReal ∂μ₀ := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine integral_mono
                (integrable_finsetSum _ fun i _ ↦ (hint i).const_mul _)
                (integrable_const _) fun φ ↦ ?_
              let evφ : C(predualBall v, ℂ) →L[ℂ] ℂ :=
                { toFun := fun g ↦ g φ
                  map_add' := fun _ _ ↦ rfl
                  map_smul' := fun _ _ ↦ rfl
                  cont := continuous_eval_const φ }
              have hevφ_norm : ‖evφ‖ ≤ 1 := by
                refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g ↦ ?_
                rw [one_mul]
                exact ContinuousMap.norm_coe_le_norm g φ
              let gφ : WeightedHolomorphic v ℂ := postcomp evφ h₀
              have hgφ_norm : ‖gφ‖ ≤ ‖h₀‖ :=
                (norm_postcomp_apply_le evφ h₀).trans
                  (mul_le_of_le_one_left h₀.norm_nonneg hevφ_norm)
              by_cases hh₀ : ‖h₀‖ = 0
              · have hh₀0 : h₀ = 0 := norm_eq_zero.1 hh₀
                simp [hh₀0, Real.zero_rpow hq.ne']
              · have hh₀_pos : 0 < ‖h₀‖ := lt_of_le_of_ne h₀.norm_nonneg (Ne.symm hh₀)
                let g₁ : WeightedHolomorphic v ℂ := ((‖h₀‖ : ℂ)⁻¹) • gφ
                have hg₁_norm : ‖g₁‖ ≤ 1 := by
                  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hh₀_pos.le]
                  calc ‖h₀‖⁻¹ * ‖gφ‖ ≤ ‖h₀‖⁻¹ * ‖h₀‖ :=
                        mul_le_mul_of_nonneg_left hgφ_norm (inv_nonneg.2 hh₀_pos.le)
                    _ = 1 := inv_mul_cancel₀ hh₀_pos.ne'
                have hφ_le : ‖WithLp.toLp p (fun i : Fin n ↦
                    (lam i * (v (x i) : ℂ)) • g₁ (x i))‖ ≤ W :=
                  le_weightedWeakSup v p lam x hg₁_norm
                have hterm_eq : (∑ i : Fin n,
                    (‖lam i‖ * v (x i)) ^ p.toReal * ‖h₀ (x i) φ‖ ^ p.toReal) =
                    ‖h₀‖ ^ p.toReal * ‖WithLp.toLp p (fun i : Fin n ↦
                      (lam i * (v (x i) : ℂ)) • g₁ (x i))‖ ^ p.toReal := by
                  rw [PiLp.norm_eq_sum hq, one_div,
                    Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hq.ne',
                    Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  have hg₁_val : ‖h₀ (x i) φ‖ = ‖h₀‖ * ‖g₁ (x i)‖ := by
                    simp only [g₁, gφ, evφ, WeightedHolomorphic.smul_apply, postcomp_apply,
                      ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul,
                      norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hh₀_pos.le]
                    field_simp [hh₀_pos.ne']
                  rw [PiLp.toLp_apply, norm_smul, norm_mul, Complex.norm_real,
                    Real.norm_of_nonneg (v.pos (x i)).le, hg₁_val,
                    Real.mul_rpow (mul_nonneg (_root_.norm_nonneg _) (v.pos (x i)).le)
                      (_root_.norm_nonneg _),
                    Real.mul_rpow hh₀_pos.le (_root_.norm_nonneg _)]
                  ring
                rw [hterm_eq, Real.mul_rpow hh₀_pos.le hW]
                exact mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (_root_.norm_nonneg _) hφ_le hq.le) (by positivity)
        _ = (‖S₀‖ * ‖h₀‖ * W) ^ p.toReal := by
              simp only [integral_const, probReal_univ, one_smul, mul_assoc]
              exact (Real.mul_rpow (_root_.norm_nonneg S₀)
                (mul_nonneg h₀.norm_nonneg hW)).symm
    rw [PiLp.norm_eq_sum hq, one_div,
      Real.rpow_inv_le_iff_of_pos (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity) hq]
    simpa [PiLp.toLp_apply] using hsum
  have hbound' : ∀ (n : ℕ) (lam : Fin n → ℂ) (x : Fin n → U),
      ‖WithLp.toLp p (fun i : Fin n ↦
        (lam i * (v (x i) : ℂ)) •
          (postcomp (S₀.comp (ContinuousMap.toLp p μ₀ ℂ)) h₀) (x i))‖ ≤
        (‖S₀‖ * ‖h₀‖) * weightedWeakSup v p lam x := by
    intro n lam x
    simpa only [postcomp_apply, ContinuousLinearMap.comp_apply] using hbound n lam x
  have hcomp_sum : IsWeightedHolomorphicSumming p
      (postcomp (S₀.comp (ContinuousMap.toLp p μ₀ ℂ)) h₀) :=
    isWeightedHolomorphicSumming_of_bound p
      (mul_nonneg (_root_.norm_nonneg S₀) h₀.norm_nonneg) hbound'
  have hcomp_le : weightedHolomorphicSummingNorm p
      (postcomp (S₀.comp (ContinuousMap.toLp p μ₀ ℂ)) h₀) ≤ ‖S₀‖ * ‖h₀‖ :=
    weightedHolomorphicSummingNorm_le p (mul_nonneg (_root_.norm_nonneg S₀) h₀.norm_nonneg) hbound'
  rw [← hfac] at hcomp_sum hcomp_le
  obtain ⟨hf_sum, hf_eq⟩ := isWeightedHolomorphicSumming_of_isometry_comp
    (fun y ↦ (canonicalLinftyEmbedding F).norm_map y) hcomp_sum
  exact ⟨hf_sum, hf_eq.le.trans hcomp_le⟩

/-- Factorization implication $(ii) \Rightarrow (iii)$ and infimum bound: for every
$f \in \Pi_p^{\mathcal{H}_v}(U, F)$ ($1 \le p \le \infty$), there exists an operator
$S \in \mathcal{L}(C(B_{\mathcal{H}_v(U)}), \ell_\infty(B_{F^*}))$ such that
$\kappa_F \circ f = S \circ \iota_U$ and
$\|S\| \|\iota_U\|_v \le \|f\|_v \le \pi_p^{\mathcal{H}_v}(f)$. -/
theorem pietsch_factorization_two_imp_three [CompleteSpace F]
    {U : Opens E} {v : HolomorphicWeight U}
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : WeightedHolomorphic v F} (hf : IsWeightedHolomorphicSumming p f) :
    ∃ S : C(predualBall v, ℂ) →L[ℂ] lp (fun _ : dualUnitBall F ↦ ℂ) ∞,
      postcomp (canonicalLinftyEmbedding F).toContinuousLinearMap f =
        postcomp S (canonicalContinuousMap v) ∧
      ‖S‖ * ‖canonicalContinuousMap v‖ ≤ weightedHolomorphicSummingNorm p f := by
  let J_clm : geometricPredual v →L[ℂ] C(predualBall v, ℂ) := evalClosedBallPredualBall v
  have hJ_iso : ∀ u : geometricPredual v, ‖J_clm u‖ = ‖u‖ := by
    intro u
    refine le_antisymm ?_ ?_
    · exact (J_clm.le_opNorm u).trans
        (mul_le_of_le_one_left (_root_.norm_nonneg u) (norm_evalClosedBallPredualBall_le v))
    · by_cases hu : u = 0
      · simp [hu]
      · obtain ⟨ψ, hψ_norm, hψ_apply⟩ := exists_dual_vector ℂ u (norm_ne_zero_iff.2 hu)
        let φ : predualBall v :=
          ⟨StrongDual.toWeakDual ψ, by
            rw [Set.mem_preimage, mem_closedBall_zero_iff]
            change ‖ψ‖ ≤ 1
            exact hψ_norm.le⟩
        have hle := ContinuousMap.norm_coe_le_norm (J_clm u) φ
        have hev : J_clm u φ = ψ u := evalClosedBallPredualBall_apply_apply v u φ
        rw [hev, hψ_apply] at hle
        simpa using hle
  let K : Submodule ℂ C(predualBall v, ℂ) := LinearMap.range J_clm.toLinearMap
  have hJ_inj : Function.Injective J_clm.toLinearMap := by
    intro u₁ u₂ hu
    rw [← sub_eq_zero, ← norm_eq_zero, ← hJ_iso (u₁ - u₂), map_sub]
    have hu' : J_clm u₁ - J_clm u₂ = 0 := sub_eq_zero.2 hu
    simp [hu']
  let e : geometricPredual v ≃ₗ[ℂ] K := LinearEquiv.ofInjective J_clm.toLinearMap hJ_inj
  have he_symm_norm : ∀ z : K, ‖e.symm z‖ = ‖z‖ := by
    intro z
    obtain ⟨u, hu⟩ := z.2
    have hzu : z = e u := Subtype.ext hu.symm
    rw [hzu, LinearEquiv.symm_apply_apply, ← Submodule.norm_coe]
    exact (hJ_iso u).symm
  let T₀ : geometricPredual v →L[ℂ] lp (fun _ : dualUnitBall F ↦ ℂ) ∞ :=
    (canonicalLinftyEmbedding F).toContinuousLinearMap.comp (linearization f)
  have hT₀_norm : ‖T₀‖ ≤ ‖f‖ := by
    calc ‖T₀‖ ≤ ‖(canonicalLinftyEmbedding F).toContinuousLinearMap‖ * ‖linearization f‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ‖f‖ := by
          rw [norm_linearization]
          refine mul_le_mul_of_nonneg_right ?_ f.norm_nonneg
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
          rw [one_mul]
          exact ((canonicalLinftyEmbedding F).norm_map y).le
      _ = ‖f‖ := one_mul _
  have h_ext : ∀ yStar : dualUnitBall F,
      ∃ ψ : C(predualBall v, ℂ) →L[ℂ] ℂ,
        (∀ z : K, ψ z = (T₀ (e.symm z)) yStar) ∧ ‖ψ‖ ≤ ‖T₀‖ := by
    intro yStar
    let ψ₀ : K →L[ℂ] ℂ :=
      { toFun := fun z ↦ (T₀ (e.symm z)) yStar
        map_add' := fun z₁ z₂ ↦ by
          rw [map_add e.symm, map_add T₀, lp.coeFn_add, Pi.add_apply]
        map_smul' := fun c z ↦ by
          rw [map_smul e.symm, map_smul T₀, lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]
        cont := AddMonoidHomClass.continuous_of_bound
          (AddMonoidHom.mk' (fun z : K ↦ (T₀ (e.symm z)) yStar) fun z₁ z₂ ↦ by
            rw [map_add e.symm, map_add T₀, lp.coeFn_add, Pi.add_apply])
          ‖T₀‖ fun z ↦ by
            calc ‖(T₀ (e.symm z)) yStar‖ ≤ ‖T₀ (e.symm z)‖ :=
                  lp.norm_apply_le_norm ENNReal.top_ne_zero (T₀ (e.symm z)) yStar
              _ ≤ ‖T₀‖ * ‖e.symm z‖ := T₀.le_opNorm _
              _ = ‖T₀‖ * ‖z‖ := by rw [he_symm_norm z] }
    have hψ₀_norm : ‖ψ₀‖ ≤ ‖T₀‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (_root_.norm_nonneg T₀) fun z ↦ ?_
      calc ‖ψ₀ z‖ ≤ ‖T₀ (e.symm z)‖ :=
            lp.norm_apply_le_norm ENNReal.top_ne_zero (T₀ (e.symm z)) yStar
        _ ≤ ‖T₀‖ * ‖e.symm z‖ := T₀.le_opNorm _
        _ = ‖T₀‖ * ‖z‖ := by rw [he_symm_norm z]
    obtain ⟨ψ, hψ_ext, hψ_norm⟩ := exists_extension_norm_eq K ψ₀
    exact ⟨ψ, fun z ↦ hψ_ext z, hψ_norm.le.trans hψ₀_norm⟩
  choose ψ hψ_ext hψ_norm using h_ext
  let S_fun (g : C(predualBall v, ℂ)) : lp (fun _ : dualUnitBall F ↦ ℂ) ∞ :=
    ⟨fun yStar ↦ ψ yStar g, memℓp_infty_iff.2 ⟨‖T₀‖ * ‖g‖, by
      rintro _ ⟨yStar, rfl⟩
      exact ((ψ yStar).le_opNorm g).trans
        (mul_le_mul_of_nonneg_right (hψ_norm yStar) (_root_.norm_nonneg g))⟩⟩
  have hS_fun_norm : ∀ g : C(predualBall v, ℂ), ‖S_fun g‖ ≤ ‖T₀‖ * ‖g‖ := by
    intro g
    refine lp.norm_le_of_forall_le
      (mul_nonneg (_root_.norm_nonneg T₀) (_root_.norm_nonneg g)) fun yStar ↦ ?_
    exact ((ψ yStar).le_opNorm g).trans
      (mul_le_mul_of_nonneg_right (hψ_norm yStar) (_root_.norm_nonneg g))
  let S : C(predualBall v, ℂ) →L[ℂ] lp (fun _ : dualUnitBall F ↦ ℂ) ∞ :=
    { toFun := S_fun
      map_add' := fun g₁ g₂ ↦ by
        ext yStar
        rw [lp.coeFn_add, Pi.add_apply]
        exact map_add (ψ yStar) g₁ g₂
      map_smul' := fun c g ↦ by
        ext yStar
        rw [lp.coeFn_smul, Pi.smul_apply]
        exact map_smul (ψ yStar) c g
      cont := AddMonoidHomClass.continuous_of_bound
        (AddMonoidHom.mk' S_fun fun g₁ g₂ ↦ by
          ext yStar
          rw [lp.coeFn_add, Pi.add_apply]
          exact map_add (ψ yStar) g₁ g₂)
        ‖T₀‖ hS_fun_norm }
  have hS_norm : ‖S‖ ≤ ‖T₀‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (_root_.norm_nonneg T₀) hS_fun_norm
  refine ⟨S, ?_, ?_⟩
  · ext x yStar
    have hz : canonicalContinuousMap v x = J_clm (canonicalMap v x) :=
      postcomp_apply _ _ _
    rw [postcomp_apply, postcomp_apply, hz]
    have hmem : J_clm (canonicalMap v x) ∈ K := ⟨canonicalMap v x, rfl⟩
    have he_symm : e.symm ⟨J_clm (canonicalMap v x), hmem⟩ = canonicalMap v x :=
      e.symm_apply_apply (canonicalMap v x)
    change (canonicalLinftyEmbedding F (f x)) yStar = ψ yStar (J_clm (canonicalMap v x))
    rw [hψ_ext yStar ⟨J_clm (canonicalMap v x), hmem⟩, he_symm]
    simp [T₀, linearization_apply_canonicalMap]
  · calc ‖S‖ * ‖canonicalContinuousMap v‖
        ≤ ‖T₀‖ * 1 :=
          mul_le_mul hS_norm (norm_canonicalContinuousMap_le v)
            (canonicalContinuousMap v).norm_nonneg (_root_.norm_nonneg T₀)
      _ = ‖T₀‖ := mul_one _
      _ ≤ ‖f‖ := hT₀_norm
      _ ≤ weightedHolomorphicSummingNorm p f := norm_le_weightedHolomorphicSummingNorm hf

/-- Combined factorization chain $(i) \Rightarrow (ii) \Rightarrow (iii)$ and norm sandwich
$\inf_{(iii)} \|S\| \|h\|_v \le \pi_p^{\mathcal{H}_v}(f) \le \inf_{(i)} \|S_0\| \|h_0\|_v$. -/
theorem pietsch_factorization_norm_sandwich [CompleteSpace F]
    {U : Opens E} {v : HolomorphicWeight U}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (f : WeightedHolomorphic v F) :
    ((∃ (h₀ : WeightedHolomorphic v C(predualBall v, ℂ))
        (μ₀ : Measure (predualBall v)) (_ : IsProbabilityMeasure μ₀)
        (S₀ : Lp ℂ p μ₀ →L[ℂ] lp (fun _ : dualUnitBall F ↦ ℂ) ∞),
        postcomp (canonicalLinftyEmbedding F).toContinuousLinearMap f =
          postcomp (S₀.comp (ContinuousMap.toLp p μ₀ ℂ)) h₀) →
      IsWeightedHolomorphicSumming p f) ∧
    (IsWeightedHolomorphicSumming p f →
      ∃ (S : C(predualBall v, ℂ) →L[ℂ] lp (fun _ : dualUnitBall F ↦ ℂ) ∞)
        (h : WeightedHolomorphic v C(predualBall v, ℂ)),
        postcomp (canonicalLinftyEmbedding F).toContinuousLinearMap f = postcomp S h ∧
        ‖S‖ * ‖h‖ ≤ weightedHolomorphicSummingNorm p f) ∧
    (∀ (h₀ : WeightedHolomorphic v C(predualBall v, ℂ))
        (μ₀ : Measure (predualBall v)) [IsProbabilityMeasure μ₀]
        (S₀ : Lp ℂ p μ₀ →L[ℂ] lp (fun _ : dualUnitBall F ↦ ℂ) ∞),
        postcomp (canonicalLinftyEmbedding F).toContinuousLinearMap f =
          postcomp (S₀.comp (ContinuousMap.toLp p μ₀ ℂ)) h₀ →
        weightedHolomorphicSummingNorm p f ≤ ‖S₀‖ * ‖h₀‖) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h₀, μ₀, hμ₀, S₀, hfac⟩
    exact (pietsch_factorization_one_imp_two hp f h₀ μ₀ S₀ hfac).1
  · intro hf
    obtain ⟨S, hfac, hnorm⟩ := pietsch_factorization_two_imp_three hf
    exact ⟨S, canonicalContinuousMap v, hfac, hnorm⟩
  · intro h₀ μ₀ hμ₀ S₀ hfac
    exact (pietsch_factorization_one_imp_two hp f h₀ μ₀ S₀ hfac).2

end PietschFactorization

end Papers.arxiv_2501_15863

end
