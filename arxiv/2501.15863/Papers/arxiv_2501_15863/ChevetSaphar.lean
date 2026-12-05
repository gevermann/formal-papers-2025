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

public import Papers.arxiv_2501_15863.Molecules

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# $p$-Chevet–Saphar $\mathcal{H}_v$-Norms on Weighted Molecules

The $p$-Chevet–Saphar $\mathcal{H}_v$-norms $d_p^{\mathcal{H}_v}$ on
$\mathrm{lin}((v\Delta_v)(U)) \otimes F$, reasonable $\mathcal{H}_v$-crossnorms, and the
identifications at $p = 1$ and $p = \infty$.

## Main declarations

* `Papers.«arxiv-2501.15863».holderConj`: conjugate exponent $p^* \in [1, \infty]$.
* `Papers.«arxiv-2501.15863».chevetSapharNorm`: the $p$-Chevet–Saphar $\mathcal{H}_v$-norm
  $d_p^{\mathcal{H}_v}(\gamma)$ on $\mathrm{lin}((v\Delta_v)(U)) \otimes F$.
* `Papers.«arxiv-2501.15863».moleculeElemDual` and
  `Papers.«arxiv-2501.15863».IsReasonableCrossnorm`: elementary dual pairings $g \otimes y^*$ and
  reasonable $\mathcal{H}_v$-crossnorms.
* `Papers.«arxiv-2501.15863».isReasonableCrossnorm_chevetSapharNorm` and
  `Papers.«arxiv-2501.15863».ChevetSapharSpace`: $d_p^{\mathcal{H}_v}$ is a reasonable
  $\mathcal{H}_v$-crossnorm for $1 \le p \le \infty$, and the bundled normed space.
* `Papers.«arxiv-2501.15863».chevetSapharNorm_one_eq_projective` and
  `Papers.«arxiv-2501.15863».chevetSapharNorm_top_eq_iSup_sum`: $d_1^{\mathcal{H}_v} = \pi$ and
  the simplified formula for $d_\infty^{\mathcal{H}_v}$.

## Source correspondence

Formalizes Section 2.2 (`arXiv:2501.15863v5`,
`On-p-summability__v2,_March_24_2026_.tex`):
* Definitions 2.4–2.5, Theorem 2.6 (`teo-che-norms`), and Proposition 2.7 (`1-nuclear-proj`),
  proved directly without invoking Proposition 2.3 or any linear-independence assumption on
  $(v\Delta_v)(U)$.
-/

public section

noncomputable section

open BoundedContinuousFunction Filter Metric Set TopologicalSpace Topology
open scoped ENNReal
open WeightedHolomorphicFunctions

namespace Papers.arxiv_2501_15863

section ConjugateExponent

/-- Conjugate exponent $p^* \in [1, \infty]$ of $p \in [1, \infty]$ satisfying
$1/p + 1/p^* = 1$. -/
def holderConj (p : ℝ≥0∞) : ℝ≥0∞ :=
  if p = 1 then ∞ else if p = ∞ then 1 else ENNReal.ofReal (p.toReal / (p.toReal - 1))

theorem holderConj_def (p : ℝ≥0∞) :
    holderConj p =
      if p = 1 then ∞ else if p = ∞ then 1 else ENNReal.ofReal (p.toReal / (p.toReal - 1)) := by
  simp [holderConj]

@[simp] theorem holderConj_one : holderConj 1 = ∞ := by simp [holderConj]
@[simp] theorem holderConj_top : holderConj ∞ = 1 := by simp [holderConj]

theorem holderConj_of_one_lt_of_ne_top {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    holderConj p = ENNReal.ofReal (p.toReal / (p.toReal - 1)) := by
  rw [holderConj_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hp1.ne'),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hp_top)]

theorem toReal_holderConj {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    (holderConj p).toReal = p.toReal / (p.toReal - 1) := by
  have hp_real : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hpos : 0 ≤ p.toReal / (p.toReal - 1) :=
    div_nonneg (zero_le_one.trans hp_real.le) (sub_nonneg.2 hp_real.le)
  rw [holderConj_of_one_lt_of_ne_top hp1 hp_top, ENNReal.toReal_ofReal hpos]

theorem real_holderConjugate_of_one_lt_of_ne_top {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    Real.HolderConjugate p.toReal (holderConj p).toReal := by
  have hp_real : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  rw [Real.holderConjugate_iff_eq_conjExponent hp_real]
  exact toReal_holderConj hp1 hp_top

theorem one_lt_holderConj_of_ne_top {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) :
    1 < holderConj p := by
  rcases eq_or_lt_of_le hp1 with rfl | hlt
  · simp
  · have hp_real : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hlt
    have hgt : 1 < p.toReal / (p.toReal - 1) := by
      rw [one_lt_div (sub_pos.2 hp_real)]; linarith
    rw [holderConj_of_one_lt_of_ne_top hlt hp_top, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans zero_lt_one hgt)).2 hgt

theorem holderConj_ne_top_of_one_lt {p : ℝ≥0∞} (hp1 : 1 < p) : holderConj p ≠ ∞ := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · simp
  · rw [holderConj_of_one_lt_of_ne_top hp1 hp_top]; exact ENNReal.ofReal_ne_top

theorem one_le_holderConj {p : ℝ≥0∞} (hp : 1 ≤ p) : 1 ≤ holderConj p := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · simp
  · exact (one_lt_holderConj_of_ne_top hp hp_top).le

theorem holderConj_holderConj {p : ℝ≥0∞} (hp : 1 ≤ p) : holderConj (holderConj p) = p := by
  rcases eq_or_lt_of_le hp with rfl | hp1
  · simp
  · rcases eq_or_ne p ∞ with rfl | hp_top
    · simp
    · have hq1 : 1 < holderConj p := one_lt_holderConj_of_ne_top hp hp_top
      have hq_top : holderConj p ≠ ∞ := holderConj_ne_top_of_one_lt hp1
      have hconj := (real_holderConjugate_of_one_lt_of_ne_top hp1 hp_top).symm
      rw [holderConj_of_one_lt_of_ne_top hq1 hq_top, ← hconj.conjugate_eq,
        ENNReal.ofReal_toReal hp_top]

instance instFactOneLeHolderConj (p : ℝ≥0∞) [Fact (1 ≤ p)] : Fact (1 ≤ holderConj p) :=
  ⟨one_le_holderConj Fact.out⟩

end ConjugateExponent

section ChevetSapharDefinition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The $p$-Chevet–Saphar $\mathcal{H}_v$-norm $d_p^{\mathcal{H}_v}(\gamma)$ on
$\mathrm{lin}((v\Delta_v)(U)) \otimes F$ for $1 \le p \le \infty$. -/
@[nolint unusedArguments]
def chevetSapharNorm {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (γ : weightedMoleculeSpace v F) : ℝ :=
  sInf {t : ℝ | ∃ (n : ℕ) (lam : Fin n → ℂ) (x : Fin n → U) (y : Fin n → F),
    IsMoleculeRep γ lam x y ∧
      t = weightedWeakSup v (holderConj p) lam x * ‖WithLp.toLp p y‖}

theorem chevetSapharNorm_def {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (γ : weightedMoleculeSpace v F) :
    chevetSapharNorm v F p γ =
      sInf {t : ℝ | ∃ (n : ℕ) (lam : Fin n → ℂ) (x : Fin n → U) (y : Fin n → F),
        IsMoleculeRep γ lam x y ∧
          t = weightedWeakSup v (holderConj p) lam x * ‖WithLp.toLp p y‖} := by
  simp [chevetSapharNorm]

private lemma chevetSapharNorm_mem_nonneg {U : Opens E} {v : HolomorphicWeight U}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {γ : weightedMoleculeSpace v F} {t : ℝ}
    (ht : t ∈ {t : ℝ | ∃ (n : ℕ) (lam : Fin n → ℂ) (x : Fin n → U) (y : Fin n → F),
      IsMoleculeRep γ lam x y ∧
        t = weightedWeakSup v (holderConj p) lam x * ‖WithLp.toLp p y‖}) :
    0 ≤ t := by
  rcases ht with ⟨n, lam, x, y, _, rfl⟩
  exact mul_nonneg (weightedWeakSup_nonneg v (holderConj p) lam x) (_root_.norm_nonneg _)

theorem chevetSapharNorm_nonneg {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (γ : weightedMoleculeSpace v F) : 0 ≤ chevetSapharNorm v F p γ :=
  (chevetSapharNorm_def v F p γ).symm ▸
    Real.sInf_nonneg fun _ ht ↦ chevetSapharNorm_mem_nonneg ht

theorem chevetSapharNorm_le {U : Opens E} {v : HolomorphicWeight U}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {γ : weightedMoleculeSpace v F} {n : ℕ} {lam : Fin n → ℂ} {x : Fin n → U} {y : Fin n → F}
    (h : IsMoleculeRep γ lam x y) :
    chevetSapharNorm v F p γ ≤ weightedWeakSup v (holderConj p) lam x * ‖WithLp.toLp p y‖ :=
  (chevetSapharNorm_def v F p γ).symm ▸
    csInf_le ⟨0, fun _ ht ↦ chevetSapharNorm_mem_nonneg ht⟩ ⟨n, lam, x, y, h, rfl⟩

private lemma norm_toLp_fin_zero {G : Type*} [NormedAddCommGroup G] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (y : Fin 0 → G) : ‖WithLp.toLp p y‖ = 0 := by
  have h : WithLp.toLp p y = 0 := by ext i; exact Fin.elim0 i
  rw [h, norm_zero]

private lemma weightedWeakSup_congr {U : Opens E} (v : HolomorphicWeight U)
    {q₁ q₂ : ℝ≥0∞} (hq : q₁ = q₂)
    {n : ℕ} (lam : Fin n → ℂ) (x : Fin n → U) :
    weightedWeakSup v q₁ lam x = weightedWeakSup v q₂ lam x := by
  subst hq; rfl

private lemma norm_apply_le_evalFunctional {U : Opens E} {v : HolomorphicWeight U}
    {g : WeightedHolomorphic v ℂ} (hg : ‖g‖ ≤ 1) (x : U) :
    ‖g x‖ ≤ ‖evalFunctional v x‖ := by
  calc ‖g x‖ = ‖evalFunctional v x g‖ := by rw [evalFunctional_apply]
    _ ≤ ‖evalFunctional v x‖ * ‖g‖ := (evalFunctional v x).le_opNorm g
    _ ≤ ‖evalFunctional v x‖ * 1 := mul_le_mul_of_nonneg_left hg (_root_.norm_nonneg _)
    _ = ‖evalFunctional v x‖ := mul_one _

private lemma norm_toLp_weighted_eq_sum {U : Opens E} {v : HolomorphicWeight U} {n : ℕ}
    (lam : Fin n → ℂ) (x : Fin n → U) (g : WeightedHolomorphic v ℂ) :
    ‖WithLp.toLp 1 (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • g (x i))‖ =
      ∑ i : Fin n, ‖lam i‖ * v (x i) * ‖g (x i)‖ := by
  rw [PiLp.norm_eq_of_L1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.toLp_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (v.pos (x i)).le]

private lemma norm_toLp_weighted_eq_iSup {U : Opens E} {v : HolomorphicWeight U} {n : ℕ}
    (lam : Fin n → ℂ) (x : Fin n → U) (g : WeightedHolomorphic v ℂ) :
    ‖WithLp.toLp ∞ (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • g (x i))‖ =
      ⨆ i : Fin n, ‖lam i‖ * v (x i) * ‖g (x i)‖ := by
  rw [PiLp.norm_eq_ciSup]
  refine iSup_congr fun i ↦ ?_
  rw [PiLp.toLp_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (v.pos (x i)).le]

private lemma norm_toLp_weighted_eq_rpow {U : Opens E} {v : HolomorphicWeight U} {q : ℝ≥0∞}
    (hq : 0 < q.toReal) {n : ℕ} (lam : Fin n → ℂ) (x : Fin n → U)
    (g : WeightedHolomorphic v ℂ) :
    ‖WithLp.toLp q (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • g (x i))‖ =
      (∑ i : Fin n,
        ‖lam i‖ ^ q.toReal * v (x i) ^ q.toReal * ‖g (x i)‖ ^ q.toReal) ^ (1 / q.toReal) := by
  rw [PiLp.norm_eq_sum hq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.toLp_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (v.pos (x i)).le,
    Real.mul_rpow (mul_nonneg (_root_.norm_nonneg _) (v.pos (x i)).le) (_root_.norm_nonneg _),
    Real.mul_rpow (_root_.norm_nonneg _) (v.pos (x i)).le]

private lemma bddAbove_iSup_weighted {U : Opens E} (v : HolomorphicWeight U) {n : ℕ}
    (lam : Fin n → ℂ) (x : Fin n → U) :
    BddAbove (Set.range fun g : Metric.closedBall (0 : WeightedHolomorphic v ℂ) 1 ↦
      ⨆ i : Fin n, ‖lam i‖ * v (x i) * ‖g.1 (x i)‖) := by
  refine ⟨∑ i : Fin n, ‖lam i‖ * v (x i) * ‖evalFunctional v (x i)‖, ?_⟩
  rintro _ ⟨g, rfl⟩
  refine Real.iSup_le (fun i ↦ ?_)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (_root_.norm_nonneg _) (v.pos _).le)
      (_root_.norm_nonneg _))
  calc ‖lam i‖ * v (x i) * ‖g.1 (x i)‖
      ≤ ‖lam i‖ * v (x i) * ‖evalFunctional v (x i)‖ := mul_le_mul_of_nonneg_left
        (norm_apply_le_evalFunctional (mem_closedBall_zero_iff.1 g.2) (x i))
        (mul_nonneg (_root_.norm_nonneg _) (v.pos _).le)
    _ ≤ ∑ j : Fin n, ‖lam j‖ * v (x j) * ‖evalFunctional v (x j)‖ :=
        Finset.single_le_sum (f := fun j : Fin n ↦ ‖lam j‖ * v (x j) * ‖evalFunctional v (x j)‖)
          (fun j _ ↦ mul_nonneg (mul_nonneg (_root_.norm_nonneg _) (v.pos (x j)).le)
            (_root_.norm_nonneg _)) (Finset.mem_univ i)

theorem weightedWeakSup_one_eq_iSup_sum {U : Opens E} (v : HolomorphicWeight U) {n : ℕ}
    (lam : Fin n → ℂ) (x : Fin n → U) :
    weightedWeakSup v 1 lam x =
      ⨆ g : Metric.closedBall (0 : WeightedHolomorphic v ℂ) 1,
        ∑ i : Fin n, ‖lam i‖ * v (x i) * ‖g.1 (x i)‖ := by
  have hnonempty : Nonempty (Metric.closedBall (0 : WeightedHolomorphic v ℂ) 1) :=
    ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  have hbdd : BddAbove (Set.range fun g : Metric.closedBall (0 : WeightedHolomorphic v ℂ) 1 ↦
      ∑ i : Fin n, ‖lam i‖ * v (x i) * ‖g.1 (x i)‖) := by
    refine ⟨∑ i : Fin n, ‖lam i‖ * v (x i) * ‖evalFunctional v (x i)‖, ?_⟩
    rintro _ ⟨g, rfl⟩
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (norm_apply_le_evalFunctional (mem_closedBall_zero_iff.1 g.2) (x i))
      (mul_nonneg (_root_.norm_nonneg _) (v.pos (x i)).le)
  refine le_antisymm ?_ (ciSup_le fun g ↦ ?_)
  · refine weightedWeakSup_le v 1 lam x fun g hg ↦ ?_
    rw [norm_toLp_weighted_eq_sum]
    exact le_ciSup hbdd ⟨g, mem_closedBall_zero_iff.2 hg⟩
  · rw [← norm_toLp_weighted_eq_sum]
    exact le_weightedWeakSup v 1 lam x (mem_closedBall_zero_iff.1 g.2)

theorem weightedWeakSup_top_eq_iSup_iSup {U : Opens E} (v : HolomorphicWeight U) {n : ℕ}
    (lam : Fin n → ℂ) (x : Fin n → U) :
    weightedWeakSup v ∞ lam x =
      ⨆ g : Metric.closedBall (0 : WeightedHolomorphic v ℂ) 1,
        ⨆ i : Fin n, ‖lam i‖ * v (x i) * ‖g.1 (x i)‖ := by
  have hnonempty : Nonempty (Metric.closedBall (0 : WeightedHolomorphic v ℂ) 1) :=
    ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  have hbdd := bddAbove_iSup_weighted v lam x
  refine le_antisymm ?_ (ciSup_le fun g ↦ ?_)
  · refine weightedWeakSup_le v ∞ lam x fun g hg ↦ ?_
    rw [norm_toLp_weighted_eq_iSup]
    exact le_ciSup hbdd ⟨g, mem_closedBall_zero_iff.2 hg⟩
  · rw [← norm_toLp_weighted_eq_iSup]
    exact le_weightedWeakSup v ∞ lam x (mem_closedBall_zero_iff.1 g.2)

theorem weightedWeakSup_eq_iSup_rpow {U : Opens E} (v : HolomorphicWeight U) {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (hq_top : q ≠ ∞) {n : ℕ} (lam : Fin n → ℂ) (x : Fin n → U) :
    weightedWeakSup v q lam x =
      ⨆ g : Metric.closedBall (0 : WeightedHolomorphic v ℂ) 1,
        (∑ i : Fin n,
          ‖lam i‖ ^ q.toReal * v (x i) ^ q.toReal * ‖g.1 (x i)‖ ^ q.toReal) ^ (1 / q.toReal) := by
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq_top
  have hnonempty : Nonempty (Metric.closedBall (0 : WeightedHolomorphic v ℂ) 1) :=
    ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  have hbdd : BddAbove (Set.range fun g : Metric.closedBall (0 : WeightedHolomorphic v ℂ) 1 ↦
      (∑ i : Fin n,
        ‖lam i‖ ^ q.toReal * v (x i) ^ q.toReal * ‖g.1 (x i)‖ ^ q.toReal) ^ (1 / q.toReal)) := by
    refine ⟨(∑ i : Fin n, ‖lam i‖ ^ q.toReal * v (x i) ^ q.toReal *
        ‖evalFunctional v (x i)‖ ^ q.toReal) ^ (1 / q.toReal), ?_⟩
    rintro _ ⟨g, rfl⟩
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) _)
          (Real.rpow_nonneg (v.pos (x i)).le _)) (Real.rpow_nonneg (_root_.norm_nonneg _) _))
      (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (_root_.norm_nonneg _)
          (norm_apply_le_evalFunctional (mem_closedBall_zero_iff.1 g.2) (x i)) hq_pos.le)
        (mul_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) _)
          (Real.rpow_nonneg (v.pos _).le _)))
      (one_div_nonneg.2 hq_pos.le)
  refine le_antisymm ?_ (ciSup_le fun g ↦ ?_)
  · refine weightedWeakSup_le v q lam x fun g hg ↦ ?_
    rw [norm_toLp_weighted_eq_rpow hq_pos]
    exact le_ciSup hbdd ⟨g, mem_closedBall_zero_iff.2 hg⟩
  · rw [← norm_toLp_weighted_eq_rpow hq_pos]
    exact le_weightedWeakSup v q lam x (mem_closedBall_zero_iff.1 g.2)

/-- Explicit formula for $d_1^{\mathcal{H}_v}(\gamma)$ using weak $\ell_\infty$ and $\ell_1$
norms. -/
theorem chevetSapharNorm_one_rep {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (γ : weightedMoleculeSpace v F) :
    chevetSapharNorm v F 1 γ =
      sInf {t : ℝ | ∃ (n : ℕ) (lam : Fin n → ℂ) (x : Fin n → U) (y : Fin n → F),
        IsMoleculeRep γ lam x y ∧
          t = (⨆ g : Metric.closedBall (0 : WeightedHolomorphic v ℂ) 1,
              ⨆ i : Fin n, ‖lam i‖ * v (x i) * ‖g.1 (x i)‖) * ∑ i : Fin n, ‖y i‖} := by
  rw [chevetSapharNorm_def]; congr 1; ext t
  refine exists_congr fun n ↦ exists_congr fun lam ↦ exists_congr fun x ↦ exists_congr fun y ↦ ?_
  rw [weightedWeakSup_congr v holderConj_one lam x, weightedWeakSup_top_eq_iSup_iSup,
    PiLp.norm_eq_of_L1]

/-- Explicit formula for $d_\infty^{\mathcal{H}_v}(\gamma)$ using weak $\ell_1$ and $\ell_\infty$
norms. -/
theorem chevetSapharNorm_top_rep {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (γ : weightedMoleculeSpace v F) :
    chevetSapharNorm v F ∞ γ =
      sInf {t : ℝ | ∃ (n : ℕ) (lam : Fin n → ℂ) (x : Fin n → U) (y : Fin n → F),
        IsMoleculeRep γ lam x y ∧
          t = (⨆ g : Metric.closedBall (0 : WeightedHolomorphic v ℂ) 1,
              ∑ i : Fin n, ‖lam i‖ * v (x i) * ‖g.1 (x i)‖) * ⨆ i : Fin n, ‖y i‖} := by
  rw [chevetSapharNorm_def]; congr 1; ext t
  refine exists_congr fun n ↦ exists_congr fun lam ↦ exists_congr fun x ↦ exists_congr fun y ↦ ?_
  rw [weightedWeakSup_congr v holderConj_top lam x, weightedWeakSup_one_eq_iSup_sum,
    PiLp.norm_eq_ciSup]

/-- Explicit $r$-power formula for $d_p^{\mathcal{H}_v}(\gamma)$ when $1 < p < \infty$. -/
theorem chevetSapharNorm_rpow_rep {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (γ : weightedMoleculeSpace v F) :
    chevetSapharNorm v F p γ =
      sInf {t : ℝ | ∃ (n : ℕ) (lam : Fin n → ℂ) (x : Fin n → U) (y : Fin n → F),
        IsMoleculeRep γ lam x y ∧
          t = (⨆ g : Metric.closedBall (0 : WeightedHolomorphic v ℂ) 1,
              (∑ i : Fin n,
                ‖lam i‖ ^ (holderConj p).toReal * v (x i) ^ (holderConj p).toReal *
                  ‖g.1 (x i)‖ ^ (holderConj p).toReal) ^ (1 / (holderConj p).toReal)) *
            (∑ i : Fin n, ‖y i‖ ^ p.toReal) ^ (1 / p.toReal)} := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  have hq_top : holderConj p ≠ ∞ := holderConj_ne_top_of_one_lt hp1
  rw [chevetSapharNorm_def]; congr 1; ext t
  refine exists_congr fun n ↦ exists_congr fun lam ↦ exists_congr fun x ↦ exists_congr fun y ↦ ?_
  rw [weightedWeakSup_eq_iSup_rpow v hq_top, PiLp.norm_eq_sum hp_pos]

end ChevetSapharDefinition

section ReasonableCrossnormDefinition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The elementary linear functional $g \otimes y^*$ on $\mathrm{lin}((v\Delta_v)(U)) \otimes F$
given by $(g \otimes y^*)(\gamma) = \gamma(g \cdot y^*)$. -/
def moleculeElemDual {U : Opens E} {v : HolomorphicWeight U} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (g : WeightedHolomorphic v ℂ) (yStar : StrongDual ℂ F) :
    weightedMoleculeSpace v F →ₗ[ℂ] ℂ where
  toFun γ := γ.1 (smulLeft g yStar)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem moleculeElemDual_apply {U : Opens E} {v : HolomorphicWeight U} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (g : WeightedHolomorphic v ℂ) (yStar : StrongDual ℂ F) (γ : weightedMoleculeSpace v F) :
    moleculeElemDual g yStar γ = γ.1 (smulLeft g yStar) := by
  simp [moleculeElemDual]

theorem moleculeElemDual_weightedEvalTensor {U : Opens E} {v : HolomorphicWeight U} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (g : WeightedHolomorphic v ℂ) (yStar : StrongDual ℂ F) (x : U) (y : F) :
    moleculeElemDual g yStar ⟨weightedEvalTensor v x y, weightedEvalTensor_mem v x y⟩ =
      (v x : ℂ) * g x * yStar y := by
  simp [moleculeElemDual_apply, weightedEvalTensor_apply, smulLeft_apply, mul_assoc]

theorem moleculeElemDual_rep {U : Opens E} {v : HolomorphicWeight U} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (g : WeightedHolomorphic v ℂ) (yStar : StrongDual ℂ F)
    {γ : weightedMoleculeSpace v F} {n : ℕ} {lam : Fin n → ℂ} {x : Fin n → U} {y : Fin n → F}
    (h : IsMoleculeRep γ lam x y) :
    moleculeElemDual g yStar γ = ∑ i : Fin n, lam i * (v (x i) : ℂ) * g (x i) * yStar (y i) := by
  rw [moleculeElemDual_apply, isMoleculeRep_apply h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [smulLeft_apply, smul_apply, smul_eq_mul]; ring

/-- A norm $\alpha$ on $\mathrm{lin}((v\Delta_v)(U)) \otimes F$ is a *reasonable
$\mathcal{H}_v$-crossnorm* if it satisfies the crossnorm identity on elementary tensors
$v(x)\delta_x \otimes y$ and the boundedness condition $\|g \otimes y^*\| \le \|g\|_v \|y^*\|$
for all $g \in \mathcal{H}_v(U)$ and $y^* \in F^*$. -/
structure IsReasonableCrossnorm {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (α : weightedMoleculeSpace v F → ℝ) : Prop where
  /-- Nonnegativity of $\alpha$. -/
  nonneg : ∀ γ : weightedMoleculeSpace v F, 0 ≤ α γ
  /-- Definiteness of $\alpha$. -/
  eq_zero_iff : ∀ γ : weightedMoleculeSpace v F, α γ = 0 ↔ γ = 0
  /-- Absolute homogeneity of $\alpha$. -/
  smul : ∀ (c : ℂ) (γ : weightedMoleculeSpace v F), α (c • γ) = ‖c‖ * α γ
  /-- Triangle inequality for $\alpha$. -/
  add_le : ∀ γ₁ γ₂ : weightedMoleculeSpace v F, α (γ₁ + γ₂) ≤ α γ₁ + α γ₂
  /-- Crossnorm identity on elementary tensors $v(x)\delta_x \otimes y$. -/
  weightedEvalTensor_eq : ∀ (x : U) (y : F),
    α ⟨weightedEvalTensor v x y, weightedEvalTensor_mem v x y⟩ =
      v x * ‖evalFunctional v x‖ * ‖y‖
  /-- Dual boundedness $\|g \otimes y^*\| \le \|g\|_v \|y^*\|$. -/
  norm_moleculeElemDual_le :
    ∀ (g : WeightedHolomorphic v ℂ) (yStar : StrongDual ℂ F) (γ : weightedMoleculeSpace v F),
      ‖moleculeElemDual g yStar γ‖ ≤ ‖g‖ * ‖yStar‖ * α γ

end ReasonableCrossnormDefinition

section ChevetSapharNormTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma weightedWeakSup_smul_left {U : Opens E} (v : HolomorphicWeight U) (q : ℝ≥0∞)
    [Fact (1 ≤ q)] (c : ℂ) {n : ℕ} (lam : Fin n → ℂ) (x : Fin n → U) :
    weightedWeakSup v q (fun i ↦ c * lam i) x = ‖c‖ * weightedWeakSup v q lam x := by
  have hnorm : ∀ g : Metric.closedBall (0 : WeightedHolomorphic v ℂ) 1,
      ‖WithLp.toLp q (fun i : Fin n ↦ ((c * lam i) * (v (x i) : ℂ)) • g.1 (x i))‖ =
        ‖c‖ * ‖WithLp.toLp q (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • g.1 (x i))‖ := by
    intro g
    have heq : WithLp.toLp q (fun i : Fin n ↦ ((c * lam i) * (v (x i) : ℂ)) • g.1 (x i)) =
        c • WithLp.toLp q (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • g.1 (x i)) := by
      ext i
      simp only [PiLp.smul_apply, smul_eq_mul]
      ring
    rw [heq, norm_smul]
  by_cases hc : c = 0
  · subst hc
    refine le_antisymm (weightedWeakSup_le v q _ x fun g _ ↦ ?_)
      (by simp [weightedWeakSup_nonneg])
    have h0 : WithLp.toLp q (fun i : Fin n ↦ ((0 * lam i) * (v (x i) : ℂ)) • g (x i)) = 0 := by
      ext i; simp
    rw [h0, norm_zero, norm_zero, zero_mul]
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.2 hc
    refine le_antisymm ?_ ?_
    · refine weightedWeakSup_le v q _ x fun g hg ↦ ?_
      have h1 := hnorm ⟨g, mem_closedBall_zero_iff.2 hg⟩
      dsimp only at h1; rw [h1]
      exact mul_le_mul_of_nonneg_left (le_weightedWeakSup v q lam x hg) hc_pos.le
    · rw [mul_comm, ← le_div_iff₀ hc_pos]
      refine weightedWeakSup_le v q lam x fun g hg ↦ ?_
      rw [le_div_iff₀ hc_pos, mul_comm]
      have h1 := hnorm ⟨g, mem_closedBall_zero_iff.2 hg⟩
      dsimp only at h1; rw [← h1]
      exact le_weightedWeakSup v q (fun i ↦ c * lam i) x hg

private lemma chevetSapharNorm_smul_le {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (c : ℂ) (γ : weightedMoleculeSpace v F) :
    chevetSapharNorm v F p (c • γ) ≤ ‖c‖ * chevetSapharNorm v F p γ := by
  by_cases hc : c = 0
  · subst hc; simp only [zero_smul, norm_zero, zero_mul]
    exact (chevetSapharNorm_le (isMoleculeRep_zero (F := F) v)).trans_eq
      (by rw [norm_toLp_fin_zero, mul_zero])
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.2 hc
    rw [mul_comm, ← div_le_iff₀ hc_pos, chevetSapharNorm_def]
    obtain ⟨n₀, lam₀, x₀, y₀, h₀⟩ := exists_isMoleculeRep γ
    refine le_csInf ⟨_, n₀, lam₀, x₀, y₀, h₀, rfl⟩ ?_
    rintro _ ⟨n, lam, x, y, h, rfl⟩
    rw [div_le_iff₀ hc_pos, mul_comm]
    refine (chevetSapharNorm_le (isMoleculeRep_smul c h)).trans_eq ?_
    rw [weightedWeakSup_smul_left, mul_assoc]

@[simp]
theorem chevetSapharNorm_zero {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    chevetSapharNorm v F p (0 : weightedMoleculeSpace v F) = 0 :=
  le_antisymm
    ((chevetSapharNorm_le (isMoleculeRep_zero (F := F) v)).trans_eq
      (by rw [norm_toLp_fin_zero, mul_zero]))
    (chevetSapharNorm_nonneg v F p _)

/-- Absolute homogeneity
$d_p^{\mathcal{H}_v}(\lambda\gamma) = |\lambda| d_p^{\mathcal{H}_v}(\gamma)$ for all
$1 \le p \le \infty$. -/
theorem chevetSapharNorm_smul {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (c : ℂ) (γ : weightedMoleculeSpace v F) :
    chevetSapharNorm v F p (c • γ) = ‖c‖ * chevetSapharNorm v F p γ := by
  refine le_antisymm (chevetSapharNorm_smul_le v F p c γ) ?_
  by_cases hc : c = 0
  · subst hc; simp
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.2 hc
    have hinv := chevetSapharNorm_smul_le v F p c⁻¹ (c • γ)
    rw [inv_smul_smul₀ hc, norm_inv] at hinv
    have hmul := mul_le_mul_of_nonneg_left hinv hc_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at hmul

private lemma isMoleculeRep_scaled_append {U : Opens E} {v : HolomorphicWeight U}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {n₁ n₂ : ℕ} {γ₁ γ₂ : weightedMoleculeSpace v F}
    {lam₁ : Fin n₁ → ℂ} {x₁ : Fin n₁ → U} {y₁ : Fin n₁ → F}
    {lam₂ : Fin n₂ → ℂ} {x₂ : Fin n₂ → U} {y₂ : Fin n₂ → F}
    (h₁ : IsMoleculeRep γ₁ lam₁ x₁ y₁) (h₂ : IsMoleculeRep γ₂ lam₂ x₂ y₂)
    {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) :
    IsMoleculeRep (γ₁ + γ₂)
      (Fin.append (fun i ↦ ((r⁻¹ : ℝ) : ℂ) * lam₁ i) (fun i ↦ ((s⁻¹ : ℝ) : ℂ) * lam₂ i))
      (Fin.append x₁ x₂)
      (Fin.append (fun i ↦ r • y₁ i) (fun i ↦ s • y₂ i)) := by
  have hscaled : ∀ {m : ℕ} {γ : weightedMoleculeSpace v F} {lam : Fin m → ℂ} {x : Fin m → U}
      {y : Fin m → F} {t : ℝ}, t ≠ 0 → IsMoleculeRep γ lam x y →
      IsMoleculeRep γ (fun i ↦ ((t⁻¹ : ℝ) : ℂ) * lam i) x (fun i ↦ t • y i) := by
    intro m γ lam x y t ht hm
    rw [isMoleculeRep_iff] at hm ⊢; rw [hm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    rw [← Complex.coe_smul, weightedEvalTensor_smul, smul_smul]
    congr 1; push_cast; field_simp [htC]
  exact isMoleculeRep_add (hscaled hr h₁) (hscaled hs h₂)

private lemma rpow_inv_mul_self_rpow {a b p q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hpq : Real.HolderConjugate p q) :
    ((a ^ (1 / p) * b ^ (-(1 / q)))⁻¹ * a) ^ q = a * b ∧
      ((a ^ (1 / p) * b ^ (-(1 / q))) * b) ^ p = a * b := by
  have h1p : 1 - 1 / p = 1 / q := by simpa [one_div] using hpq.one_sub_inv
  have h1q : 1 - 1 / q = 1 / p := by simpa [one_div] using hpq.symm.one_sub_inv
  constructor
  · have hbase : (a ^ (1 / p) * b ^ (-(1 / q)))⁻¹ * a = (a * b) ^ (1 / q) := by
      rw [mul_inv, ← Real.rpow_neg ha.le, ← Real.rpow_neg hb.le, neg_neg,
        mul_assoc, mul_comm (b ^ (1 / q)), ← mul_assoc]
      nth_rw 2 [← Real.rpow_one a]
      rw [← Real.rpow_add ha, ← sub_eq_neg_add, h1p, ← Real.mul_rpow ha.le hb.le]
    rw [hbase, ← Real.rpow_mul (mul_pos ha hb).le, one_div_mul_cancel hpq.symm.ne_zero,
      Real.rpow_one]
  · have hbase : (a ^ (1 / p) * b ^ (-(1 / q))) * b = (a * b) ^ (1 / p) := by
      rw [mul_assoc]; nth_rw 2 [← Real.rpow_one b]
      rw [← Real.rpow_add hb, add_comm (-(1 / q)), ← sub_eq_add_neg, h1q,
        ← Real.mul_rpow ha.le hb.le]
    rw [hbase, ← Real.rpow_mul (mul_pos ha hb).le, one_div_mul_cancel hpq.ne_zero, Real.rpow_one]

private lemma exists_rep_lt_chevetSapharNorm {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (γ : weightedMoleculeSpace v F) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (lam : Fin n → ℂ) (x : Fin n → U) (y : Fin n → F),
      IsMoleculeRep γ lam x y ∧
        weightedWeakSup v (holderConj p) lam x * ‖WithLp.toLp p y‖ <
          chevetSapharNorm v F p γ + ε := by
  obtain ⟨n₀, lam₀, x₀, y₀, h₀⟩ := exists_isMoleculeRep γ
  have hne : {t : ℝ | ∃ (n : ℕ) (lam : Fin n → ℂ) (x : Fin n → U) (y : Fin n → F),
      IsMoleculeRep γ lam x y ∧
        t = weightedWeakSup v (holderConj p) lam x * ‖WithLp.toLp p y‖}.Nonempty :=
    ⟨_, n₀, lam₀, x₀, y₀, h₀, rfl⟩
  have hlt : sInf {t : ℝ | ∃ (n : ℕ) (lam : Fin n → ℂ) (x : Fin n → U) (y : Fin n → F),
      IsMoleculeRep γ lam x y ∧
        t = weightedWeakSup v (holderConj p) lam x * ‖WithLp.toLp p y‖} <
      chevetSapharNorm v F p γ + ε := by
    rw [← chevetSapharNorm_def]; exact lt_add_of_pos_right _ hε
  obtain ⟨t, ⟨n, lam, x, y, h, rfl⟩, ht⟩ := exists_lt_of_csInf_lt hne hlt
  exact ⟨n, lam, x, y, h, ht⟩

private lemma scaled_weighted_eval_le_one {U : Opens E} {v : HolomorphicWeight U} {n : ℕ}
    (lam : Fin n → ℂ) (x : Fin n → U) {g : WeightedHolomorphic v ℂ} (hg : ‖g‖ ≤ 1)
    {r : ℝ} (hr : 0 < r) (hA : weightedWeakSup v ∞ lam x ≤ r) (j : Fin n) :
    ‖((r⁻¹ : ℝ) : ℂ) * lam j‖ * v (x j) * ‖g (x j)‖ ≤ 1 := by
  have hj : ‖lam j‖ * v (x j) * ‖g (x j)‖ ≤ weightedWeakSup v ∞ lam x := by
    calc ‖lam j‖ * v (x j) * ‖g (x j)‖
        ≤ ‖WithLp.toLp ∞ (fun k : Fin n ↦ (lam k * (v (x k) : ℂ)) • g (x k))‖ := by
          simpa [PiLp.toLp_apply, smul_eq_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (v.pos (x j)).le] using
            PiLp.norm_apply_le
              (WithLp.toLp ∞ (fun k : Fin n ↦ (lam k * (v (x k) : ℂ)) • g (x k))) j
      _ ≤ weightedWeakSup v ∞ lam x := le_weightedWeakSup v ∞ lam x hg
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
  calc r⁻¹ * ‖lam j‖ * v (x j) * ‖g (x j)‖ = r⁻¹ * (‖lam j‖ * v (x j) * ‖g (x j)‖) := by ring
    _ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left (hj.trans hA) (inv_nonneg.2 hr.le)
    _ = 1 := inv_mul_cancel₀ hr.ne'

private lemma sum_scaled_weighted_eval_le {U : Opens E} {v : HolomorphicWeight U} {n : ℕ}
    (lam : Fin n → ℂ) (x : Fin n → U) {g : WeightedHolomorphic v ℂ} (hg : ‖g‖ ≤ 1)
    {r : ℝ} (hr : 0 < r) :
    ∑ i : Fin n, ‖((r⁻¹ : ℝ) : ℂ) * lam i‖ * v (x i) * ‖g (x i)‖ ≤
      r⁻¹ * weightedWeakSup v 1 lam x := by
  have hg1 : ∑ i : Fin n, ‖lam i‖ * v (x i) * ‖g (x i)‖ ≤ weightedWeakSup v 1 lam x := by
    rw [← norm_toLp_weighted_eq_sum]; exact le_weightedWeakSup v 1 lam x hg
  calc ∑ i : Fin n, ‖((r⁻¹ : ℝ) : ℂ) * lam i‖ * v (x i) * ‖g (x i)‖
      = r⁻¹ * ∑ i : Fin n, ‖lam i‖ * v (x i) * ‖g (x i)‖ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]; ring
    _ ≤ r⁻¹ * weightedWeakSup v 1 lam x := mul_le_mul_of_nonneg_left hg1 (inv_nonneg.2 hr.le)

private lemma sum_scaled_weighted_rpow_le {U : Opens E} {v : HolomorphicWeight U}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq_top : q ≠ ∞) {n : ℕ} (lam : Fin n → ℂ) (x : Fin n → U)
    {g : WeightedHolomorphic v ℂ} (hg : ‖g‖ ≤ 1) {r : ℝ} (hr : 0 < r) :
    ∑ i : Fin n, ‖((r⁻¹ : ℝ) : ℂ) * lam i‖ ^ q.toReal * v (x i) ^ q.toReal *
        ‖g (x i)‖ ^ q.toReal ≤
      (r⁻¹ * weightedWeakSup v q lam x) ^ q.toReal := by
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq_top
  have hle := le_weightedWeakSup v q lam x hg
  rw [norm_toLp_weighted_eq_rpow hq_pos] at hle
  have hsum_nn : 0 ≤ ∑ i : Fin n,
      ‖lam i‖ ^ q.toReal * v (x i) ^ q.toReal * ‖g (x i)‖ ^ q.toReal :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) _)
      (Real.rpow_nonneg (v.pos (x i)).le _)) (Real.rpow_nonneg (_root_.norm_nonneg _) _)
  have hg1 : ∑ i : Fin n, ‖lam i‖ ^ q.toReal * v (x i) ^ q.toReal * ‖g (x i)‖ ^ q.toReal ≤
      weightedWeakSup v q lam x ^ q.toReal := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hsum_nn _) hle hq_pos.le
    rwa [← Real.rpow_mul hsum_nn, one_div_mul_cancel hq_pos.ne', Real.rpow_one] at hpow
  have heq : ∑ i : Fin n, ‖((r⁻¹ : ℝ) : ℂ) * lam i‖ ^ q.toReal * v (x i) ^ q.toReal *
        ‖g (x i)‖ ^ q.toReal =
      r⁻¹ ^ q.toReal * ∑ i : Fin n, ‖lam i‖ ^ q.toReal * v (x i) ^ q.toReal *
        ‖g (x i)‖ ^ q.toReal := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hr.le),
      Real.mul_rpow (inv_nonneg.2 hr.le) (_root_.norm_nonneg _)]
    ring
  rw [heq, Real.mul_rpow (inv_nonneg.2 hr.le) (weightedWeakSup_nonneg v q lam x)]
  exact mul_le_mul_of_nonneg_left hg1 (Real.rpow_nonneg (inv_nonneg.2 hr.le) _)

private lemma add_delta_mul_le {a b ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hε : 0 < ε) :
    let δ := min 1 (ε / (2 * (a + b + 1)))
    (a + δ) * (b + δ) ≤ a * b + ε / 2 := by
  intro δ
  have hmul : δ * (a + b + δ) ≤ (ε / (2 * (a + b + 1))) * (a + b + 1) :=
    mul_le_mul (min_le_right _ _) (by linarith [min_le_left 1 (ε / (2 * (a + b + 1)))])
      (add_nonneg (add_nonneg ha hb) (le_min zero_le_one (by positivity))) (by positivity)
  have heq : (ε / (2 * (a + b + 1))) * (a + b + 1) = ε / 2 := by
    have hpos : a + b + 1 ≠ 0 := by linarith
    field_simp [hpos]
  linarith [hmul, heq]

private lemma div_add_one_mul_le {a b ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hε : 0 < ε) :
    (ε / (a + b + 1)) * (a + b) ≤ ε := by
  have hdiv : (a + b) / (a + b + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  calc (ε / (a + b + 1)) * (a + b) = ε * ((a + b) / (a + b + 1)) := by ring
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hdiv hε.le
    _ = ε := mul_one _

private lemma chevetSapharNorm_add_le_aux {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (γ₁ γ₂ : weightedMoleculeSpace v F) {ε : ℝ} (hε : 0 < ε) :
    chevetSapharNorm v F p (γ₁ + γ₂) ≤
      chevetSapharNorm v F p γ₁ + chevetSapharNorm v F p γ₂ + 3 * ε := by
  obtain ⟨n₁, lam₁, x₁, y₁, h₁, ht₁⟩ := exists_rep_lt_chevetSapharNorm v F p γ₁ hε
  obtain ⟨n₂, lam₂, x₂, y₂, h₂, ht₂⟩ := exists_rep_lt_chevetSapharNorm v F p γ₂ hε
  set A₁ := weightedWeakSup v (holderConj p) lam₁ x₁
  set A₂ := weightedWeakSup v (holderConj p) lam₂ x₂
  set B₁ := ‖WithLp.toLp p y₁‖
  set B₂ := ‖WithLp.toLp p y₂‖
  have hA₁ : 0 ≤ A₁ := weightedWeakSup_nonneg v (holderConj p) lam₁ x₁
  have hA₂ : 0 ≤ A₂ := weightedWeakSup_nonneg v (holderConj p) lam₂ x₂
  have hB₁ : 0 ≤ B₁ := _root_.norm_nonneg _
  have hB₂ : 0 ≤ B₂ := _root_.norm_nonneg _
  rcases eq_or_lt_of_le (Fact.out : 1 ≤ p) with rfl | hp1
  · set δ : ℝ := ε / (B₁ + B₂ + 1)
    have hδ : 0 < δ := div_pos hε (by linarith)
    set r : ℝ := A₁ + δ; set s : ℝ := A₂ + δ
    have hr : 0 < r := add_pos_of_nonneg_of_pos hA₁ hδ
    have hs : 0 < s := add_pos_of_nonneg_of_pos hA₂ hδ
    have hrep := isMoleculeRep_scaled_append h₁ h₂ hr.ne' hs.ne'
    have hA_le : weightedWeakSup v (holderConj 1)
        (Fin.append (fun i ↦ ((r⁻¹ : ℝ) : ℂ) * lam₁ i) (fun i ↦ ((s⁻¹ : ℝ) : ℂ) * lam₂ i))
        (Fin.append x₁ x₂) ≤ 1 := by
      rw [weightedWeakSup_congr v holderConj_one, weightedWeakSup_top_eq_iSup_iSup]
      have hne : Nonempty (Metric.closedBall (0 : WeightedHolomorphic v ℂ) 1) :=
        ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
      refine ciSup_le fun g ↦ Real.iSup_le (Fin.addCases ?_ ?_) zero_le_one
      · intro j; simp only [Fin.append_left]
        exact scaled_weighted_eval_le_one lam₁ x₁ (mem_closedBall_zero_iff.1 g.2) hr
          (by rw [← weightedWeakSup_congr v holderConj_one lam₁ x₁]; linarith) j
      · intro j; simp only [Fin.append_right]
        exact scaled_weighted_eval_le_one lam₂ x₂ (mem_closedBall_zero_iff.1 g.2) hs
          (by rw [← weightedWeakSup_congr v holderConj_one lam₂ x₂]; linarith) j
    have hB_eq : ‖WithLp.toLp 1 (Fin.append (fun i ↦ r • y₁ i) (fun i ↦ s • y₂ i))‖ =
        r * B₁ + s * B₂ := by
      rw [PiLp.norm_eq_of_L1, Fin.sum_univ_add]; congr 1
      · simp only [B₁, PiLp.norm_eq_of_L1, Fin.append_left, norm_smul, Real.norm_of_nonneg hr.le,
          ← Finset.mul_sum]
      · simp only [B₂, PiLp.norm_eq_of_L1, Fin.append_right, norm_smul, Real.norm_of_nonneg hs.le,
          ← Finset.mul_sum]
    calc chevetSapharNorm v F 1 (γ₁ + γ₂)
        ≤ _ * _ := chevetSapharNorm_le hrep
      _ ≤ 1 * (r * B₁ + s * B₂) := by
          rw [hB_eq]
          exact mul_le_mul_of_nonneg_right hA_le
            (add_nonneg (mul_nonneg hr.le hB₁) (mul_nonneg hs.le hB₂))
      _ = A₁ * B₁ + A₂ * B₂ + δ * (B₁ + B₂) := by dsimp only [r, s]; ring
      _ ≤ chevetSapharNorm v F 1 γ₁ + chevetSapharNorm v F 1 γ₂ + 3 * ε := by
          linarith [ht₁, ht₂, div_add_one_mul_le hB₁ hB₂ hε]
  · rcases eq_or_ne p ∞ with rfl | hp_top
    · set δ : ℝ := ε / (A₁ + A₂ + 1)
      have hδ : 0 < δ := div_pos hε (by linarith)
      set r : ℝ := (B₁ + δ)⁻¹; set s : ℝ := (B₂ + δ)⁻¹
      have hr : 0 < r := inv_pos.2 (add_pos_of_nonneg_of_pos hB₁ hδ)
      have hs : 0 < s := inv_pos.2 (add_pos_of_nonneg_of_pos hB₂ hδ)
      have hrep := isMoleculeRep_scaled_append h₁ h₂ hr.ne' hs.ne'
      have hB_le : ‖WithLp.toLp ∞ (Fin.append (fun i ↦ r • y₁ i) (fun i ↦ s • y₂ i))‖ ≤ 1 := by
        rw [PiLp.norm_eq_ciSup]
        refine Real.iSup_le (Fin.addCases ?_ ?_) zero_le_one
        · intro j
          have hj : ‖y₁ j‖ ≤ B₁ := by simpa [B₁] using PiLp.norm_apply_le (WithLp.toLp ∞ y₁) j
          simp only [Fin.append_left, norm_smul, Real.norm_of_nonneg hr.le]
          calc r * ‖y₁ j‖ ≤ r * (B₁ + δ) := mul_le_mul_of_nonneg_left (by linarith) hr.le
            _ = 1 := inv_mul_cancel₀ (add_pos_of_nonneg_of_pos hB₁ hδ).ne'
        · intro j
          have hj : ‖y₂ j‖ ≤ B₂ := by simpa [B₂] using PiLp.norm_apply_le (WithLp.toLp ∞ y₂) j
          simp only [Fin.append_right, norm_smul, Real.norm_of_nonneg hs.le]
          calc s * ‖y₂ j‖ ≤ s * (B₂ + δ) := mul_le_mul_of_nonneg_left (by linarith) hs.le
            _ = 1 := inv_mul_cancel₀ (add_pos_of_nonneg_of_pos hB₂ hδ).ne'
      have hA_le : weightedWeakSup v (holderConj ∞)
          (Fin.append (fun i ↦ ((r⁻¹ : ℝ) : ℂ) * lam₁ i) (fun i ↦ ((s⁻¹ : ℝ) : ℂ) * lam₂ i))
          (Fin.append x₁ x₂) ≤ r⁻¹ * A₁ + s⁻¹ * A₂ := by
        rw [weightedWeakSup_congr v holderConj_top]
        refine weightedWeakSup_le v 1 _ _ fun g hg ↦ ?_
        rw [norm_toLp_weighted_eq_sum, Fin.sum_univ_add]
        have hs1 := sum_scaled_weighted_eval_le lam₁ x₁ hg hr
        have hs2 := sum_scaled_weighted_eval_le lam₂ x₂ hg hs
        rw [← weightedWeakSup_congr v holderConj_top lam₁ x₁] at hs1
        rw [← weightedWeakSup_congr v holderConj_top lam₂ x₂] at hs2
        simpa only [Fin.append_left, Fin.append_right] using add_le_add hs1 hs2
      calc chevetSapharNorm v F ∞ (γ₁ + γ₂)
          ≤ _ * _ := chevetSapharNorm_le hrep
        _ ≤ (r⁻¹ * A₁ + s⁻¹ * A₂) * 1 :=
            mul_le_mul hA_le hB_le (_root_.norm_nonneg _)
              (add_nonneg (mul_nonneg (inv_nonneg.2 hr.le) hA₁)
                (mul_nonneg (inv_nonneg.2 hs.le) hA₂))
        _ = A₁ * B₁ + A₂ * B₂ + δ * (A₁ + A₂) := by
            rw [mul_one, show r⁻¹ = B₁ + δ from inv_inv _, show s⁻¹ = B₂ + δ from inv_inv _]; ring
        _ ≤ chevetSapharNorm v F ∞ γ₁ + chevetSapharNorm v F ∞ γ₂ + 3 * ε := by
            linarith [ht₁, ht₂, div_add_one_mul_le hA₁ hA₂ hε]
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
      have hq1 : 1 < holderConj p := one_lt_holderConj_of_ne_top hp1.le hp_top
      have hq_top : holderConj p ≠ ∞ := holderConj_ne_top_of_one_lt hp1
      have hq_pos : 0 < (holderConj p).toReal :=
        ENNReal.toReal_pos (zero_lt_one.trans hq1).ne' hq_top
      have hpq : Real.HolderConjugate p.toReal (holderConj p).toReal :=
        real_holderConjugate_of_one_lt_of_ne_top hp1 hp_top
      set p₀ : ℝ := p.toReal; set q₀ : ℝ := (holderConj p).toReal
      set δ₁ : ℝ := min 1 (ε / (2 * (A₁ + B₁ + 1)))
      set δ₂ : ℝ := min 1 (ε / (2 * (A₂ + B₂ + 1)))
      have hδ₁_pos : 0 < δ₁ := lt_min zero_lt_one (div_pos hε (by linarith))
      have hδ₂_pos : 0 < δ₂ := lt_min zero_lt_one (div_pos hε (by linarith))
      set A₁' : ℝ := A₁ + δ₁; set B₁' : ℝ := B₁ + δ₁
      set A₂' : ℝ := A₂ + δ₂; set B₂' : ℝ := B₂ + δ₂
      have hA₁' : 0 < A₁' := add_pos_of_nonneg_of_pos hA₁ hδ₁_pos
      have hB₁' : 0 < B₁' := add_pos_of_nonneg_of_pos hB₁ hδ₁_pos
      have hA₂' : 0 < A₂' := add_pos_of_nonneg_of_pos hA₂ hδ₂_pos
      have hB₂' : 0 < B₂' := add_pos_of_nonneg_of_pos hB₂ hδ₂_pos
      set r : ℝ := A₁' ^ (1 / p₀) * B₁' ^ (-(1 / q₀))
      set s : ℝ := A₂' ^ (1 / p₀) * B₂' ^ (-(1 / q₀))
      have hr : 0 < r := mul_pos (Real.rpow_pos_of_pos hA₁' _) (Real.rpow_pos_of_pos hB₁' _)
      have hs : 0 < s := mul_pos (Real.rpow_pos_of_pos hA₂' _) (Real.rpow_pos_of_pos hB₂' _)
      have hrep := isMoleculeRep_scaled_append h₁ h₂ hr.ne' hs.ne'
      set lam₃ :=
        Fin.append (fun i ↦ ((r⁻¹ : ℝ) : ℂ) * lam₁ i) (fun i ↦ ((s⁻¹ : ℝ) : ℂ) * lam₂ i)
      set x₃ := Fin.append x₁ x₂
      set y₃ := Fin.append (fun i ↦ r • y₁ i) (fun i ↦ s • y₂ i)
      set A := weightedWeakSup v (holderConj p) lam₃ x₃
      set B := ‖WithLp.toLp p y₃‖
      have hA_rpow : A ^ q₀ ≤ (r⁻¹ * A₁) ^ q₀ + (s⁻¹ * A₂) ^ q₀ := by
        have hsup_le : A ≤ ((r⁻¹ * A₁) ^ q₀ + (s⁻¹ * A₂) ^ q₀) ^ (1 / q₀) := by
          dsimp only [A]; rw [weightedWeakSup_eq_iSup_rpow v hq_top]
          have hne : Nonempty (Metric.closedBall (0 : WeightedHolomorphic v ℂ) 1) :=
            ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
          refine ciSup_le fun g ↦ Real.rpow_le_rpow
            (Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg
              (Real.rpow_nonneg (_root_.norm_nonneg _) _)
              (Real.rpow_nonneg (v.pos (x₃ i)).le _)) (Real.rpow_nonneg (_root_.norm_nonneg _) _))
            ?_ (one_div_nonneg.2 hq_pos.le)
          change ∑ i : Fin (n₁ + n₂), ‖lam₃ i‖ ^ q₀ * v (x₃ i) ^ q₀ * ‖g.1 (x₃ i)‖ ^ q₀ ≤
            (r⁻¹ * A₁) ^ q₀ + (s⁻¹ * A₂) ^ q₀
          rw [Fin.sum_univ_add]
          have hs1 :=
            sum_scaled_weighted_rpow_le hq_top lam₁ x₁ (mem_closedBall_zero_iff.1 g.2) hr
          have hs2 :=
            sum_scaled_weighted_rpow_le hq_top lam₂ x₂ (mem_closedBall_zero_iff.1 g.2) hs
          simpa [lam₃, x₃, Fin.append_left, Fin.append_right] using add_le_add hs1 hs2
        have hpow := Real.rpow_le_rpow (weightedWeakSup_nonneg v (holderConj p) lam₃ x₃) hsup_le
          hq_pos.le
        rwa [← Real.rpow_mul (add_nonneg
            (Real.rpow_nonneg (mul_nonneg (inv_nonneg.2 hr.le) hA₁) _)
            (Real.rpow_nonneg (mul_nonneg (inv_nonneg.2 hs.le) hA₂) _)),
          one_div_mul_cancel hq_pos.ne', Real.rpow_one] at hpow
      have hB_rpow : B ^ p₀ = (r * B₁) ^ p₀ + (s * B₂) ^ p₀ := by
        have hrpow_norm : ∀ {m : ℕ} (z : Fin m → F),
            ‖WithLp.toLp p z‖ ^ p₀ = ∑ i : Fin m, ‖z i‖ ^ p₀ := fun z ↦ by
          dsimp only [p₀]
          rw [PiLp.norm_eq_sum hp_pos, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦
            Real.rpow_nonneg (_root_.norm_nonneg _) _), one_div_mul_cancel hp_pos.ne',
            Real.rpow_one]
        rw [hrpow_norm y₃, Fin.sum_univ_add, Real.mul_rpow hr.le hB₁, Real.mul_rpow hs.le hB₂,
          hrpow_norm y₁, hrpow_norm y₂, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [y₃, Fin.append_left, norm_smul, Real.norm_of_nonneg hr.le]
          exact Real.mul_rpow hr.le (_root_.norm_nonneg _)
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [y₃, Fin.append_right, norm_smul, Real.norm_of_nonneg hs.le]
          exact Real.mul_rpow hs.le (_root_.norm_nonneg _)
      obtain ⟨hr_A, hr_B⟩ := rpow_inv_mul_self_rpow hA₁' hB₁' hpq
      obtain ⟨hs_A, hs_B⟩ := rpow_inv_mul_self_rpow hA₂' hB₂' hpq
      have hA_rpow' : A ^ q₀ ≤ A₁' * B₁' + A₂' * B₂' := by
        calc A ^ q₀ ≤ (r⁻¹ * A₁) ^ q₀ + (s⁻¹ * A₂) ^ q₀ := hA_rpow
          _ ≤ (r⁻¹ * A₁') ^ q₀ + (s⁻¹ * A₂') ^ q₀ := by gcongr <;> linarith [hδ₁_pos, hδ₂_pos]
          _ = A₁' * B₁' + A₂' * B₂' := by rw [hr_A, hs_A]
      have hB_rpow' : B ^ p₀ ≤ A₁' * B₁' + A₂' * B₂' := by
        calc B ^ p₀ = (r * B₁) ^ p₀ + (s * B₂) ^ p₀ := hB_rpow
          _ ≤ (r * B₁') ^ p₀ + (s * B₂') ^ p₀ := by gcongr <;> linarith [hδ₁_pos, hδ₂_pos]
          _ = A₁' * B₁' + A₂' * B₂' := by rw [hr_B, hs_B]
      have hAB_le : A * B ≤ A₁' * B₁' + A₂' * B₂' := by
        calc A * B ≤ A ^ q₀ / q₀ + B ^ p₀ / p₀ := Real.young_inequality_of_nonneg
              (weightedWeakSup_nonneg v (holderConj p) lam₃ x₃) (_root_.norm_nonneg _) hpq.symm
          _ ≤ (A₁' * B₁' + A₂' * B₂') / q₀ + (A₁' * B₁' + A₂' * B₂') / p₀ :=
              add_le_add (div_le_div_of_nonneg_right hA_rpow' hq_pos.le)
                (div_le_div_of_nonneg_right hB_rpow' hp_pos.le)
          _ = (A₁' * B₁' + A₂' * B₂') * (q₀⁻¹ + p₀⁻¹) := by ring
          _ = A₁' * B₁' + A₂' * B₂' := by rw [hpq.symm.inv_add_inv_eq_one, mul_one]
      calc chevetSapharNorm v F p (γ₁ + γ₂)
          ≤ A * B := chevetSapharNorm_le hrep
        _ ≤ A₁' * B₁' + A₂' * B₂' := hAB_le
        _ ≤ (A₁ * B₁ + ε / 2) + (A₂ * B₂ + ε / 2) :=
            add_le_add (add_delta_mul_le hA₁ hB₁ hε) (add_delta_mul_le hA₂ hB₂ hε)
        _ ≤ chevetSapharNorm v F p γ₁ + chevetSapharNorm v F p γ₂ + 3 * ε := by
            linarith [ht₁, ht₂]

/-- Triangle inequality
$d_p^{\mathcal{H}_v}(\gamma_1 + \gamma_2) \le
  d_p^{\mathcal{H}_v}(\gamma_1) + d_p^{\mathcal{H}_v}(\gamma_2)$
for all $1 \le p \le \infty$. -/
theorem chevetSapharNorm_add_le {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (γ₁ γ₂ : weightedMoleculeSpace v F) :
    chevetSapharNorm v F p (γ₁ + γ₂) ≤
      chevetSapharNorm v F p γ₁ + chevetSapharNorm v F p γ₂ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h := chevetSapharNorm_add_le_aux v F p γ₁ γ₂ (by positivity : 0 < ε / 3)
  linarith

private lemma chevetSapharNorm_sum_le {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {ι : Type*} (s : Finset ι) (f : ι → weightedMoleculeSpace v F) :
    chevetSapharNorm v F p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, chevetSapharNorm v F p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (chevetSapharNorm_add_le v F p _ _).trans (add_le_add le_rfl ih)

private lemma sum_weighted_mul_norm_le {U : Opens E} {v : HolomorphicWeight U}
    {F : Type*} [NormedAddCommGroup F] (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ}
    (lam : Fin n → ℂ) (x : Fin n → U) (y : Fin n → F) (g : WeightedHolomorphic v ℂ) :
    ∑ i : Fin n, ‖lam i‖ * v (x i) * ‖g (x i)‖ * ‖y i‖ ≤
      ‖WithLp.toLp (holderConj p) (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • g (x i))‖ *
        ‖WithLp.toLp p y‖ := by
  rcases eq_or_lt_of_le (Fact.out : 1 ≤ p) with rfl | hp1
  · calc ∑ i : Fin n, ‖lam i‖ * v (x i) * ‖g (x i)‖ * ‖y i‖
        ≤ ∑ i : Fin n,
            ‖WithLp.toLp (holderConj 1)
              (fun j : Fin n ↦ (lam j * (v (x j) : ℂ)) • g (x j))‖ * ‖y i‖ := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (_root_.norm_nonneg _)
          simpa [PiLp.toLp_apply, smul_eq_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (v.pos (x i)).le] using
            PiLp.norm_apply_le (WithLp.toLp (holderConj 1)
              (fun j : Fin n ↦ (lam j * (v (x j) : ℂ)) • g (x j))) i
      _ = ‖WithLp.toLp (holderConj 1)
            (fun j : Fin n ↦ (lam j * (v (x j) : ℂ)) • g (x j))‖ * ‖WithLp.toLp 1 y‖ := by
          rw [← Finset.mul_sum, PiLp.norm_eq_of_L1]
  · rcases eq_or_ne p ∞ with rfl | hp_top
    · calc ∑ i : Fin n, ‖lam i‖ * v (x i) * ‖g (x i)‖ * ‖y i‖
          ≤ ∑ i : Fin n, (‖lam i‖ * v (x i) * ‖g (x i)‖) * ‖WithLp.toLp ∞ y‖ := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
              (by simpa using PiLp.norm_apply_le (WithLp.toLp ∞ y) i)
              (mul_nonneg (mul_nonneg (_root_.norm_nonneg _) (v.pos (x i)).le)
                (_root_.norm_nonneg _))
        _ = ‖WithLp.toLp (holderConj ∞)
              (fun j : Fin n ↦ (lam j * (v (x j) : ℂ)) • g (x j))‖ * ‖WithLp.toLp ∞ y‖ := by
            rw [← Finset.sum_mul, holderConj_top, norm_toLp_weighted_eq_sum]
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
      have hq1 : 1 < holderConj p := one_lt_holderConj_of_ne_top hp1.le hp_top
      have hq_top : holderConj p ≠ ∞ := holderConj_ne_top_of_one_lt hp1
      have hq_pos : 0 < (holderConj p).toReal :=
        ENNReal.toReal_pos (zero_lt_one.trans hq1).ne' hq_top
      have hqp : Real.HolderConjugate (holderConj p).toReal p.toReal :=
        (real_holderConjugate_of_one_lt_of_ne_top hp1 hp_top).symm
      have hHolder := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ
        (f := fun i : Fin n ↦ ‖lam i‖ * v (x i) * ‖g (x i)‖)
        (g := fun i : Fin n ↦ ‖y i‖) hqp
        (fun i _ ↦ mul_nonneg (mul_nonneg (_root_.norm_nonneg _) (v.pos (x i)).le)
          (_root_.norm_nonneg _))
        (fun i _ ↦ _root_.norm_nonneg _)
      refine hHolder.trans_eq ?_
      rw [norm_toLp_weighted_eq_rpow hq_pos, PiLp.norm_eq_sum hp_pos]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.mul_rpow (mul_nonneg (_root_.norm_nonneg _) (v.pos (x i)).le)
        (_root_.norm_nonneg _), Real.mul_rpow (_root_.norm_nonneg _) (v.pos (x i)).le]

/-- Dual pairing bound:
$|(g \otimes y^*)(\gamma)| \le \|g\|_v \|y^*\| d_p^{\mathcal{H}_v}(\gamma)$ for all
$g \in \mathcal{H}_v(U)$, $y^* \in F^*$, $\gamma \in \mathrm{lin}((v\Delta_v)(U)) \otimes F$,
and $1 \le p \le \infty$. -/
theorem norm_moleculeElemDual_le_chevetSapharNorm {U : Opens E} {v : HolomorphicWeight U}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : WeightedHolomorphic v ℂ) (yStar : StrongDual ℂ F)
    (γ : weightedMoleculeSpace v F) :
    ‖moleculeElemDual g yStar γ‖ ≤ ‖g‖ * ‖yStar‖ * chevetSapharNorm v F p γ := by
  by_cases hg0 : g = 0
  · subst hg0
    have hsm : smulLeft (0 : WeightedHolomorphic v ℂ) yStar = 0 := by ext x; simp
    simp [moleculeElemDual_apply, hsm]
  · by_cases hy0 : yStar = 0
    · subst hy0
      have hsm : smulLeft g (0 : StrongDual ℂ F) = 0 := by ext x; simp
      simp [moleculeElemDual_apply, hsm]
    · have hg_pos : 0 < ‖g‖ := norm_pos_iff.2 hg0
      have hy_pos : 0 < ‖yStar‖ := norm_pos_iff.2 hy0
      have hden_pos : 0 < ‖g‖ * ‖yStar‖ := mul_pos hg_pos hy_pos
      let g₀ : WeightedHolomorphic v ℂ := ((‖g‖ : ℂ)⁻¹) • g
      have hg₀_norm : ‖g₀‖ ≤ 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hg_pos.le,
          inv_mul_cancel₀ hg_pos.ne']
      rw [mul_comm (‖g‖ * ‖yStar‖), ← div_le_iff₀ hden_pos, chevetSapharNorm_def]
      obtain ⟨n₀, lam₀, x₀, y₀, h₀⟩ := exists_isMoleculeRep γ
      refine le_csInf ⟨_, n₀, lam₀, x₀, y₀, h₀, rfl⟩ ?_
      rintro _ ⟨n, lam, x, y, h, rfl⟩
      rw [div_le_iff₀ hden_pos, mul_comm _ (‖g‖ * ‖yStar‖)]
      have hg_eq : ∀ u : U, ‖g u‖ = ‖g‖ * ‖g₀ u‖ := fun u ↦ by
        simp only [g₀, WeightedHolomorphic.smul_apply, smul_eq_mul, norm_mul, norm_inv,
          Complex.norm_real, Real.norm_of_nonneg hg_pos.le]
        field_simp [hg_pos.ne']
      calc ‖moleculeElemDual g yStar γ‖
          = ‖∑ i : Fin n, lam i * (v (x i) : ℂ) * g (x i) * yStar (y i)‖ := by
            rw [moleculeElemDual_rep g yStar h]
        _ ≤ ∑ i : Fin n, ‖lam i * (v (x i) : ℂ) * g (x i) * yStar (y i)‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin n, (‖g‖ * ‖yStar‖) * (‖lam i‖ * v (x i) * ‖g₀ (x i)‖ * ‖y i‖) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (v.pos (x i)).le, hg_eq (x i)]
            calc ‖lam i‖ * v (x i) * (‖g‖ * ‖g₀ (x i)‖) * ‖yStar (y i)‖
                ≤ ‖lam i‖ * v (x i) * (‖g‖ * ‖g₀ (x i)‖) * (‖yStar‖ * ‖y i‖) :=
                  mul_le_mul_of_nonneg_left (yStar.le_opNorm (y i))
                    (mul_nonneg (mul_nonneg (_root_.norm_nonneg _) (v.pos _).le)
                      (mul_nonneg hg_pos.le (_root_.norm_nonneg _)))
              _ = (‖g‖ * ‖yStar‖) * (‖lam i‖ * v (x i) * ‖g₀ (x i)‖ * ‖y i‖) := by ring
        _ = (‖g‖ * ‖yStar‖) * ∑ i : Fin n, ‖lam i‖ * v (x i) * ‖g₀ (x i)‖ * ‖y i‖ := by
            rw [← Finset.mul_sum]
        _ ≤ (‖g‖ * ‖yStar‖) * (‖WithLp.toLp (holderConj p)
              (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • g₀ (x i))‖ * ‖WithLp.toLp p y‖) :=
            mul_le_mul_of_nonneg_left (sum_weighted_mul_norm_le p lam x y g₀) hden_pos.le
        _ ≤ (‖g‖ * ‖yStar‖) * (weightedWeakSup v (holderConj p) lam x * ‖WithLp.toLp p y‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (le_weightedWeakSup v (holderConj p) lam x hg₀_norm)
                (_root_.norm_nonneg _))
              hden_pos.le

/-- Definiteness of $d_p^{\mathcal{H}_v}$:
$d_p^{\mathcal{H}_v}(\gamma) = 0 \iff \gamma = 0$ for all $1 \le p \le \infty$. -/
theorem chevetSapharNorm_eq_zero_iff {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (γ : weightedMoleculeSpace v F) :
    chevetSapharNorm v F p γ = 0 ↔ γ = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, chevetSapharNorm_zero]⟩
  have hdual : ∀ (g : WeightedHolomorphic v ℂ) (yStar : StrongDual ℂ F),
      moleculeElemDual g yStar γ = 0 := fun g yStar ↦ by
    have hle := norm_moleculeElemDual_le_chevetSapharNorm p g yStar γ
    rw [h0, mul_zero] at hle
    exact norm_eq_zero.1 (le_antisymm hle (_root_.norm_nonneg _))
  obtain ⟨n, lam, x, y, hrep⟩ := exists_isMoleculeRep γ
  let S : Submodule ℂ F := Submodule.span ℂ (Set.range y)
  have hfin : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range y)
  let d : ℕ := Module.finrank ℂ S
  let b : Module.Basis (Fin d) ℂ S := Module.finBasis ℂ S
  have hext : ∀ j : Fin d, ∃ yStar : StrongDual ℂ F, ∀ u : S, yStar (u : F) = b.coord j u :=
    fun j ↦ by
      obtain ⟨yStar, hyStar, _⟩ :=
        exists_extension_norm_eq S (LinearMap.toContinuousLinearMap (b.coord j))
      exact ⟨yStar, fun u ↦ by simpa using hyStar u⟩
  choose yStar hyStar using hext
  refine Subtype.ext (ContinuousLinearMap.ext fun f ↦ ?_)
  have hy_expand : ∀ i : Fin n, y i = ∑ j : Fin d, yStar j (y i) • (b j : F) := fun i ↦ by
    let u : S := ⟨y i, Submodule.subset_span ⟨i, rfl⟩⟩
    have hu_coe : (∑ j : Fin d, b.coord j u • b j : S).1 = y i :=
      congrArg Subtype.val (b.sum_repr u)
    conv_lhs => rw [← hu_coe, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [SetLike.val_smul, ← hyStar j u]
  have hf_expand : ∀ i : Fin n,
      f (x i) (y i) = ∑ j : Fin d, yStar j (y i) * f (x i) (b j : F) := fun i ↦ by
    conv_lhs => rw [hy_expand i]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  rw [isMoleculeRep_apply hrep]
  simp only [hf_expand, Finset.mul_sum]
  rw [Finset.sum_comm]
  change ∑ j : Fin d, ∑ i : Fin n, lam i * (v (x i) : ℂ) * (yStar j (y i) * f (x i) (b j : F)) =
    (0 : StrongDual ℂ (WeightedHolomorphic v (StrongDual ℂ F))) f
  rw [zero_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  let fj : WeightedHolomorphic v ℂ := postcomp (ContinuousLinearMap.apply ℂ ℂ (b j : F)) f
  have hterm : ∑ i : Fin n, lam i * (v (x i) : ℂ) * (yStar j (y i) * f (x i) (b j : F)) =
      moleculeElemDual fj (yStar j) γ := by
    rw [moleculeElemDual_rep fj (yStar j) hrep]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [fj, postcomp_apply, ContinuousLinearMap.apply_apply]; ring
  rw [hterm, hdual]

/-- Crossnorm identity on elementary tensors:
$d_p^{\mathcal{H}_v}(v(x)\delta_x \otimes y) = v(x) \|\delta_x\| \|y\|$ for all
$x \in U$, $y \in F$, and $1 \le p \le \infty$. -/
theorem chevetSapharNorm_weightedEvalTensor {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : U) (y : F) :
    chevetSapharNorm v F p ⟨weightedEvalTensor v x y, weightedEvalTensor_mem v x y⟩ =
      v x * ‖evalFunctional v x‖ * ‖y‖ := by
  refine le_antisymm ?_ ?_
  · have hle := chevetSapharNorm_le (p := p) (isMoleculeRep_single (F := F) v x y)
    have hweak : weightedWeakSup v (holderConj p) (fun _ : Fin 1 ↦ (1 : ℂ)) (fun _ ↦ x) ≤
        v x * ‖evalFunctional v x‖ := by
      refine weightedWeakSup_le v (holderConj p) _ _ fun g hg ↦ ?_
      have heq : WithLp.toLp (holderConj p)
          (fun _ : Fin 1 ↦ ((1 : ℂ) * (v x : ℂ)) • g x) =
          PiLp.single (holderConj p) (0 : Fin 1) ((v x : ℂ) * g x) := by
        ext i; fin_cases i; simp [smul_eq_mul]
      rw [heq, PiLp.norm_single, norm_mul, Complex.norm_real, Real.norm_of_nonneg (v.pos x).le]
      exact mul_le_mul_of_nonneg_left (norm_apply_le_evalFunctional hg x) (v.pos x).le
    have hy1 : ‖WithLp.toLp p (fun _ : Fin 1 ↦ y)‖ = ‖y‖ := by
      have heq : WithLp.toLp p (fun _ : Fin 1 ↦ y) = PiLp.single p (0 : Fin 1) y := by
        ext i; fin_cases i; simp
      rw [heq, PiLp.norm_single]
    rw [hy1] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right hweak (_root_.norm_nonneg _))
  · by_cases hy : y = 0
    · subst hy; simpa using chevetSapharNorm_nonneg v F p _
    · obtain ⟨yStar, hyStar_norm, hyStar_val⟩ := exists_dual_vector ℂ y (norm_ne_zero_iff.2 hy)
      obtain ⟨gx, hgx_mem, hgx_val⟩ := exists_norm_attaining_evalFunctional v x
      have hgx_norm : ‖gx‖ ≤ 1 := mem_closedBall_zero_iff.1 hgx_mem
      have hdual := norm_moleculeElemDual_le_chevetSapharNorm p gx yStar
        ⟨weightedEvalTensor v x y, weightedEvalTensor_mem v x y⟩
      have hmul : moleculeElemDual gx yStar
          ⟨weightedEvalTensor v x y, weightedEvalTensor_mem v x y⟩ =
          (v x : ℂ) * (‖evalFunctional v x‖ : ℂ) * (‖y‖ : ℂ) := by
        simp [hgx_val, hyStar_val, mul_assoc]
      have hval : ‖moleculeElemDual gx yStar
          ⟨weightedEvalTensor v x y, weightedEvalTensor_mem v x y⟩‖ =
          v x * ‖evalFunctional v x‖ * ‖y‖ := by
        rw [hmul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (v.pos x).le, Real.norm_of_nonneg (_root_.norm_nonneg _),
          Real.norm_of_nonneg (_root_.norm_nonneg _)]
      rw [hval] at hdual
      calc v x * ‖evalFunctional v x‖ * ‖y‖
          ≤ ‖gx‖ * ‖yStar‖ *
              chevetSapharNorm v F p ⟨weightedEvalTensor v x y, weightedEvalTensor_mem v x y⟩ :=
            hdual
        _ ≤ 1 * 1 *
              chevetSapharNorm v F p ⟨weightedEvalTensor v x y, weightedEvalTensor_mem v x y⟩ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hgx_norm hyStar_norm.le (_root_.norm_nonneg _) zero_le_one)
              (chevetSapharNorm_nonneg v F p _)
        _ = chevetSapharNorm v F p ⟨weightedEvalTensor v x y, weightedEvalTensor_mem v x y⟩ := by
            simp

/-- $d_p^{\mathcal{H}_v}$ is a reasonable $\mathcal{H}_v$-crossnorm on
$\mathrm{lin}((v\Delta_v)(U)) \otimes F$ for every $1 \le p \le \infty$. -/
theorem isReasonableCrossnorm_chevetSapharNorm {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsReasonableCrossnorm v F (chevetSapharNorm v F p) where
  nonneg := chevetSapharNorm_nonneg v F p
  eq_zero_iff := chevetSapharNorm_eq_zero_iff v F p
  smul := chevetSapharNorm_smul v F p
  add_le := chevetSapharNorm_add_le v F p
  weightedEvalTensor_eq := chevetSapharNorm_weightedEvalTensor v F p
  norm_moleculeElemDual_le := norm_moleculeElemDual_le_chevetSapharNorm p

end ChevetSapharNormTheorem

section ChevetSapharSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The normed space $\mathrm{lin}((v\Delta_v)(U)) \otimes_{d_p^{\mathcal{H}_v}} F$ obtained by
equipping `weightedMoleculeSpace v F` with the $p$-Chevet–Saphar $\mathcal{H}_v$-norm
$d_p^{\mathcal{H}_v}$. -/
structure ChevetSapharSpace {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)] where
  /-- Underlying $F$-valued $\mathcal{H}_v$-molecule. -/
  toMolecule : weightedMoleculeSpace v F

@[ext]
theorem ChevetSapharSpace.ext {U : Opens E} {v : HolomorphicWeight U} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {γ₁ γ₂ : ChevetSapharSpace v F p} (h : γ₁.toMolecule = γ₂.toMolecule) : γ₁ = γ₂ := by
  cases γ₁; cases γ₂; congr

instance instZeroChevetSapharSpace {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Zero (ChevetSapharSpace v F p) where
  zero := ⟨0⟩

instance instAddChevetSapharSpace {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Add (ChevetSapharSpace v F p) where
  add γ₁ γ₂ := ⟨γ₁.toMolecule + γ₂.toMolecule⟩

instance instNegChevetSapharSpace {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Neg (ChevetSapharSpace v F p) where
  neg γ := ⟨-γ.toMolecule⟩

instance instSubChevetSapharSpace {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Sub (ChevetSapharSpace v F p) where
  sub γ₁ γ₂ := ⟨γ₁.toMolecule - γ₂.toMolecule⟩

instance instSMulChevetSapharSpace {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    SMul ℂ (ChevetSapharSpace v F p) where
  smul c γ := ⟨c • γ.toMolecule⟩

@[simp]
theorem ChevetSapharSpace.toMolecule_zero {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (0 : ChevetSapharSpace v F p).toMolecule = 0 := rfl

@[simp]
theorem ChevetSapharSpace.toMolecule_add {U : Opens E} {v : HolomorphicWeight U} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (γ₁ γ₂ : ChevetSapharSpace v F p) :
    (γ₁ + γ₂).toMolecule = γ₁.toMolecule + γ₂.toMolecule := rfl

@[simp]
theorem ChevetSapharSpace.toMolecule_neg {U : Opens E} {v : HolomorphicWeight U} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (γ : ChevetSapharSpace v F p) : (-γ).toMolecule = -γ.toMolecule := rfl

@[simp]
theorem ChevetSapharSpace.toMolecule_sub {U : Opens E} {v : HolomorphicWeight U} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (γ₁ γ₂ : ChevetSapharSpace v F p) :
    (γ₁ - γ₂).toMolecule = γ₁.toMolecule - γ₂.toMolecule := rfl

@[simp]
theorem ChevetSapharSpace.toMolecule_smul {U : Opens E} {v : HolomorphicWeight U} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (c : ℂ) (γ : ChevetSapharSpace v F p) : (c • γ).toMolecule = c • γ.toMolecule := rfl

instance instAddCommGroupChevetSapharSpace {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    AddCommGroup (ChevetSapharSpace v F p) where
  add_assoc _ _ _ := ChevetSapharSpace.ext (by simp [add_assoc])
  zero_add _ := ChevetSapharSpace.ext (by simp)
  add_zero _ := ChevetSapharSpace.ext (by simp)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel γ := ChevetSapharSpace.ext (by
    simp only [ChevetSapharSpace.toMolecule_add, ChevetSapharSpace.toMolecule_neg,
      ChevetSapharSpace.toMolecule_zero]
    exact neg_add_cancel γ.toMolecule)
  add_comm _ _ := ChevetSapharSpace.ext (by simp [add_comm])
  sub_eq_add_neg γ₁ γ₂ := ChevetSapharSpace.ext (by
    simp only [ChevetSapharSpace.toMolecule_sub, ChevetSapharSpace.toMolecule_add,
      ChevetSapharSpace.toMolecule_neg]
    exact sub_eq_add_neg γ₁.toMolecule γ₂.toMolecule)

instance instModuleChevetSapharSpace {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Module ℂ (ChevetSapharSpace v F p) where
  one_smul _ := ChevetSapharSpace.ext (by simp)
  mul_smul _ _ _ := ChevetSapharSpace.ext (by simp [mul_smul])
  smul_zero _ := ChevetSapharSpace.ext (by simp)
  smul_add _ _ _ := ChevetSapharSpace.ext (by simp [smul_add])
  add_smul _ _ _ := ChevetSapharSpace.ext (by simp [add_smul])
  zero_smul _ := ChevetSapharSpace.ext (by simp)

instance instNormChevetSapharSpace {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Norm (ChevetSapharSpace v F p) where
  norm γ := chevetSapharNorm v F p γ.toMolecule

theorem ChevetSapharSpace.norm_def {U : Opens E} {v : HolomorphicWeight U} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (γ : ChevetSapharSpace v F p) : ‖γ‖ = chevetSapharNorm v F p γ.toMolecule := rfl

instance instNormedAddCommGroupChevetSapharSpace {U : Opens E} (v : HolomorphicWeight U)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    NormedAddCommGroup (ChevetSapharSpace v F p) :=
  NormedAddCommGroup.ofCore
    { norm_nonneg γ := by
        rw [ChevetSapharSpace.norm_def]; exact chevetSapharNorm_nonneg v F p _
      norm_eq_zero_iff {γ} := by
        rw [ChevetSapharSpace.norm_def, chevetSapharNorm_eq_zero_iff]
        exact ⟨fun h ↦ ChevetSapharSpace.ext h,
          fun h ↦ by rw [h, ChevetSapharSpace.toMolecule_zero]⟩
      norm_smul (c : ℂ) γ := by
        rw [ChevetSapharSpace.norm_def, ChevetSapharSpace.norm_def,
          ChevetSapharSpace.toMolecule_smul]
        exact chevetSapharNorm_smul v F p c γ.toMolecule
      norm_triangle γ₁ γ₂ := by
        rw [ChevetSapharSpace.norm_def, ChevetSapharSpace.norm_def, ChevetSapharSpace.norm_def,
          ChevetSapharSpace.toMolecule_add]
        exact chevetSapharNorm_add_le v F p γ₁.toMolecule γ₂.toMolecule }

instance instNormedSpaceChevetSapharSpace {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    NormedSpace ℂ (ChevetSapharSpace v F p) where
  toModule := inferInstance
  norm_smul_le c γ := by
    rw [ChevetSapharSpace.norm_def, ChevetSapharSpace.norm_def, ChevetSapharSpace.toMolecule_smul]
    exact (chevetSapharNorm_smul v F p c γ.toMolecule).le

/-- Linear equivalence between `ChevetSapharSpace v F p` and `weightedMoleculeSpace v F`. -/
def ChevetSapharSpace.toMoleculeEquiv {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ChevetSapharSpace v F p ≃ₗ[ℂ] weightedMoleculeSpace v F where
  toFun γ := γ.toMolecule
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  invFun γ := ⟨γ⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem ChevetSapharSpace.toMoleculeEquiv_apply {U : Opens E} (v : HolomorphicWeight U)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (γ : ChevetSapharSpace v F p) :
    ChevetSapharSpace.toMoleculeEquiv v F p γ = γ.toMolecule := by
  simp [ChevetSapharSpace.toMoleculeEquiv]

/-- Canonical embedding of a molecule into `ChevetSapharSpace v F p`. -/
def ChevetSapharSpace.ofMolecule {U : Opens E} {v : HolomorphicWeight U} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (γ : weightedMoleculeSpace v F) : ChevetSapharSpace v F p :=
  (ChevetSapharSpace.toMoleculeEquiv v F p).symm γ

@[simp] theorem ChevetSapharSpace.toMolecule_ofMolecule {U : Opens E} {v : HolomorphicWeight U}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (γ : weightedMoleculeSpace v F) : (ChevetSapharSpace.ofMolecule p γ).toMolecule = γ := by
  simp [ChevetSapharSpace.ofMolecule, ChevetSapharSpace.toMoleculeEquiv]

@[simp] theorem ChevetSapharSpace.ofMolecule_toMolecule {U : Opens E} {v : HolomorphicWeight U}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (γ : ChevetSapharSpace v F p) : ChevetSapharSpace.ofMolecule p γ.toMolecule = γ :=
  ChevetSapharSpace.ext (ChevetSapharSpace.toMolecule_ofMolecule p γ.toMolecule)

@[simp] theorem ChevetSapharSpace.ofMolecule_zero {U : Opens E} {v : HolomorphicWeight U}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ChevetSapharSpace.ofMolecule p (0 : weightedMoleculeSpace v F) = 0 :=
  ChevetSapharSpace.ext (by simp)

@[simp] theorem ChevetSapharSpace.ofMolecule_add {U : Opens E} {v : HolomorphicWeight U}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (γ₁ γ₂ : weightedMoleculeSpace v F) :
    ChevetSapharSpace.ofMolecule p (γ₁ + γ₂) =
      ChevetSapharSpace.ofMolecule p γ₁ + ChevetSapharSpace.ofMolecule p γ₂ :=
  ChevetSapharSpace.ext (by simp)

@[simp] theorem ChevetSapharSpace.ofMolecule_neg {U : Opens E} {v : HolomorphicWeight U}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (γ : weightedMoleculeSpace v F) :
    ChevetSapharSpace.ofMolecule p (-γ) = -ChevetSapharSpace.ofMolecule p γ :=
  ChevetSapharSpace.ext (by simp)

@[simp] theorem ChevetSapharSpace.ofMolecule_sub {U : Opens E} {v : HolomorphicWeight U}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (γ₁ γ₂ : weightedMoleculeSpace v F) :
    ChevetSapharSpace.ofMolecule p (γ₁ - γ₂) =
      ChevetSapharSpace.ofMolecule p γ₁ - ChevetSapharSpace.ofMolecule p γ₂ :=
  ChevetSapharSpace.ext (by simp)

@[simp] theorem ChevetSapharSpace.ofMolecule_smul {U : Opens E} {v : HolomorphicWeight U}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (c : ℂ) (γ : weightedMoleculeSpace v F) :
    ChevetSapharSpace.ofMolecule p (c • γ) = c • ChevetSapharSpace.ofMolecule p γ :=
  ChevetSapharSpace.ext (by simp)

@[simp] theorem ChevetSapharSpace.norm_ofMolecule {U : Opens E} {v : HolomorphicWeight U}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (γ : weightedMoleculeSpace v F) :
    ‖ChevetSapharSpace.ofMolecule p γ‖ = chevetSapharNorm v F p γ := by
  rw [ChevetSapharSpace.norm_def, ChevetSapharSpace.toMolecule_ofMolecule]

end ChevetSapharSpace

section Proposition37

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Equality $d_1^{\mathcal{H}_v}(\gamma) = \pi(\gamma)$ for every $F$-valued
$\mathcal{H}_v$-molecule $\gamma$. -/
theorem chevetSapharNorm_one_eq_projective {U : Opens E} {v : HolomorphicWeight U}
    (γ : weightedMoleculeSpace v F) :
    chevetSapharNorm v F 1 γ = moleculeProjectiveNorm γ := by
  refine le_antisymm ?_ ?_
  · rw [moleculeProjectiveNorm_def]
    obtain ⟨n₀, lam₀, x₀, y₀, h₀⟩ := exists_isMoleculeRep γ
    refine le_csInf ⟨_, n₀, lam₀, x₀, y₀, h₀, rfl⟩ ?_
    rintro _ ⟨n, lam, x, y, h, rfl⟩
    let elem : Fin n → weightedMoleculeSpace v F := fun i ↦
      ⟨weightedEvalTensor v (x i) (y i), weightedEvalTensor_mem v (x i) (y i)⟩
    have hrep_mol : γ = ∑ i : Fin n, lam i • elem i := by
      ext f; rw [isMoleculeRep_apply h, Submodule.coe_sum, sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [elem, smul_eq_mul, mul_assoc]
    calc chevetSapharNorm v F 1 γ
        = chevetSapharNorm v F 1 (∑ i : Fin n, lam i • elem i) := congrArg _ hrep_mol
      _ ≤ ∑ i : Fin n, chevetSapharNorm v F 1 (lam i • elem i) :=
          chevetSapharNorm_sum_le v F 1 Finset.univ _
      _ = ∑ i : Fin n, ‖lam i‖ * v (x i) * ‖evalFunctional v (x i)‖ * ‖y i‖ :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [chevetSapharNorm_smul, chevetSapharNorm_weightedEvalTensor]; ring
  · rw [chevetSapharNorm_def]
    obtain ⟨n₀, lam₀, x₀, y₀, h₀⟩ := exists_isMoleculeRep γ
    refine le_csInf ⟨_, n₀, lam₀, x₀, y₀, h₀, rfl⟩ ?_
    rintro _ ⟨n, lam, x, y, h, rfl⟩
    have hcoord : ∀ i : Fin n, ‖lam i‖ * v (x i) * ‖evalFunctional v (x i)‖ ≤
        weightedWeakSup v (holderConj 1) lam x := fun i ↦ by
      rw [weightedWeakSup_congr v holderConj_one, weightedWeakSup_top_eq_iSup_iSup,
        norm_evalFunctional_eq_iSup]
      have hne : Nonempty (Metric.closedBall (0 : WeightedHolomorphic v ℂ) 1) :=
        ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
      have hbdd := bddAbove_iSup_weighted v lam x
      rw [Real.mul_iSup_of_nonneg (mul_nonneg (_root_.norm_nonneg _) (v.pos (x i)).le)]
      refine ciSup_le fun g ↦ ?_
      have hbdd_g : BddAbove (Set.range fun j : Fin n ↦ ‖lam j‖ * v (x j) * ‖g.1 (x j)‖) :=
        Set.Finite.bddAbove (Set.finite_range _)
      exact (le_ciSup hbdd_g i).trans (le_ciSup hbdd g)
    calc moleculeProjectiveNorm γ
        ≤ ∑ i : Fin n, ‖lam i‖ * v (x i) * ‖evalFunctional v (x i)‖ * ‖y i‖ :=
          moleculeProjectiveNorm_le h
      _ ≤ ∑ i : Fin n, weightedWeakSup v (holderConj 1) lam x * ‖y i‖ :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (hcoord i) (_root_.norm_nonneg _)
      _ = weightedWeakSup v (holderConj 1) lam x * ‖WithLp.toLp 1 y‖ := by
          rw [← Finset.mul_sum, PiLp.norm_eq_of_L1]

/-- Simplified supremum formula for $d_\infty^{\mathcal{H}_v}(\gamma)$ on
$\mathrm{lin}((v\Delta_v)(U)) \otimes F$. -/
theorem chevetSapharNorm_top_eq_iSup_sum {U : Opens E} {v : HolomorphicWeight U}
    (γ : weightedMoleculeSpace v F) :
    chevetSapharNorm v F ∞ γ =
      sInf {t : ℝ | ∃ (n : ℕ) (lam : Fin n → ℂ) (x : Fin n → U) (y : Fin n → F),
        IsMoleculeRep γ lam x y ∧
          t = ⨆ g : Metric.closedBall (0 : WeightedHolomorphic v ℂ) 1,
            ∑ i : Fin n, ‖lam i‖ * v (x i) * ‖g.1 (x i)‖ * ‖y i‖} := by
  have hne_ball : Nonempty (Metric.closedBall (0 : WeightedHolomorphic v ℂ) 1) :=
    ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  have hbdd_sum : ∀ (n : ℕ) (lam : Fin n → ℂ) (x : Fin n → U) (y : Fin n → F),
      BddAbove (Set.range fun g : Metric.closedBall (0 : WeightedHolomorphic v ℂ) 1 ↦
        ∑ i : Fin n, ‖lam i‖ * v (x i) * ‖g.1 (x i)‖ * ‖y i‖) := fun n lam x y ↦ by
    refine ⟨∑ i : Fin n, ‖lam i‖ * v (x i) * ‖evalFunctional v (x i)‖ * ‖y i‖, ?_⟩
    rintro _ ⟨g, rfl⟩
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (norm_apply_le_evalFunctional (mem_closedBall_zero_iff.1 g.2) (x i))
        (mul_nonneg (_root_.norm_nonneg _) (v.pos (x i)).le))
      (_root_.norm_nonneg _)
  have hnonneg_sup : ∀ (n : ℕ) (lam : Fin n → ℂ) (x : Fin n → U) (y : Fin n → F),
      0 ≤ ⨆ g : Metric.closedBall (0 : WeightedHolomorphic v ℂ) 1,
        ∑ i : Fin n, ‖lam i‖ * v (x i) * ‖g.1 (x i)‖ * ‖y i‖ := fun n lam x y ↦
    le_trans (by simp)
      (le_ciSup (hbdd_sum n lam x y) ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
  refine le_antisymm ?_ ?_
  · obtain ⟨n₀, lam₀, x₀, y₀, h₀⟩ := exists_isMoleculeRep γ
    refine le_csInf ⟨_, n₀, lam₀, x₀, y₀, h₀, rfl⟩ ?_
    rintro _ ⟨n, lam, x, y, h, rfl⟩
    classical
    let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ y i ≠ 0
    let e : Fin S.card ≃ S := S.equivFin.symm
    let idx : Fin S.card → Fin n := fun j ↦ (e j).1
    let lam' : Fin S.card → ℂ := fun j ↦ lam (idx j) * (‖y (idx j)‖ : ℂ)
    let x' : Fin S.card → U := fun j ↦ x (idx j)
    let y' : Fin S.card → F := fun j ↦ ((‖y (idx j)‖ : ℂ)⁻¹) • y (idx j)
    have hrep' : IsMoleculeRep γ lam' x' y' := by
      rw [isMoleculeRep_iff] at h ⊢; rw [h]
      have hsub : ∑ i : Fin n, lam i • weightedEvalTensor v (x i) (y i) =
          ∑ i ∈ S, lam i • weightedEvalTensor v (x i) (y i) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ y i ≠ 0)]
        have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬y i ≠ 0),
            lam i • weightedEvalTensor v (x i) (y i) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have hyi : y i = 0 := not_not.1 (Finset.mem_filter.1 hi).2
            ext f; simp [hyi]
        rw [hzero, add_zero]
      rw [hsub]
      have heq_sum : ∑ j : Fin S.card, lam' j • weightedEvalTensor v (x' j) (y' j) =
          ∑ j : Fin S.card, lam (idx j) • weightedEvalTensor v (x (idx j)) (y (idx j)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hn_ne : (‖y (idx j)‖ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.2 (Finset.mem_filter.1 (e j).2).2)
        dsimp only [lam', x', y']
        rw [weightedEvalTensor_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hn_ne, mul_one]
      rw [heq_sum]
      exact ((Fintype.sum_equiv e
          (fun j ↦ lam (idx j) • weightedEvalTensor v (x (idx j)) (y (idx j)))
          (fun s : S ↦ lam s.1 • weightedEvalTensor v (x s.1) (y s.1))
          (fun _ ↦ rfl)).trans
        (Finset.sum_coe_sort S
          (fun i ↦ lam i • weightedEvalTensor v (x i) (y i)))).symm
    have hy'_norm : ‖WithLp.toLp ∞ y'‖ ≤ 1 := by
      rw [PiLp.norm_eq_ciSup]
      refine Real.iSup_le (fun j ↦ ?_) zero_le_one
      have hpos : 0 < ‖y (idx j)‖ := norm_pos_iff.2 (Finset.mem_filter.1 (e j).2).2
      simp only [y', norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
        inv_mul_cancel₀ hpos.ne', le_rfl]
    have hweak_le : weightedWeakSup v (holderConj ∞) lam' x' ≤
        ⨆ g : Metric.closedBall (0 : WeightedHolomorphic v ℂ) 1,
          ∑ i : Fin n, ‖lam i‖ * v (x i) * ‖g.1 (x i)‖ * ‖y i‖ := by
      rw [weightedWeakSup_congr v holderConj_top]
      refine weightedWeakSup_le v 1 lam' x' fun g hg ↦ ?_
      rw [norm_toLp_weighted_eq_sum]
      have hsum_eq : ∑ j : Fin S.card, ‖lam' j‖ * v (x' j) * ‖g (x' j)‖ =
          ∑ i ∈ S, ‖lam i‖ * v (x i) * ‖g (x i)‖ * ‖y i‖ := by
        have hterm : ∑ j : Fin S.card, ‖lam' j‖ * v (x' j) * ‖g (x' j)‖ =
            ∑ j : Fin S.card,
              ‖lam (idx j)‖ * v (x (idx j)) * ‖g (x (idx j))‖ * ‖y (idx j)‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [lam', x', norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (_root_.norm_nonneg _)]; ring
        rw [hterm]
        exact (Fintype.sum_equiv e
            (fun j ↦ ‖lam (idx j)‖ * v (x (idx j)) * ‖g (x (idx j))‖ * ‖y (idx j)‖)
            (fun s : S ↦ ‖lam s.1‖ * v (x s.1) * ‖g (x s.1)‖ * ‖y s.1‖)
            (fun _ ↦ rfl)).trans
          (Finset.sum_coe_sort S (fun i ↦ ‖lam i‖ * v (x i) * ‖g (x i)‖ * ‖y i‖))
      rw [hsum_eq]
      have hle_full : ∑ i ∈ S, ‖lam i‖ * v (x i) * ‖g (x i)‖ * ‖y i‖ ≤
          ∑ i : Fin n, ‖lam i‖ * v (x i) * ‖g (x i)‖ * ‖y i‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ ↦
          mul_nonneg (mul_nonneg (mul_nonneg (_root_.norm_nonneg _) (v.pos (x i)).le)
            (_root_.norm_nonneg _)) (_root_.norm_nonneg _)
      exact hle_full.trans (le_ciSup (hbdd_sum n lam x y) ⟨g, mem_closedBall_zero_iff.2 hg⟩)
    calc chevetSapharNorm v F ∞ γ
        ≤ weightedWeakSup v (holderConj ∞) lam' x' * ‖WithLp.toLp ∞ y'‖ :=
          chevetSapharNorm_le hrep'
      _ ≤ (⨆ g : Metric.closedBall (0 : WeightedHolomorphic v ℂ) 1,
            ∑ i : Fin n, ‖lam i‖ * v (x i) * ‖g.1 (x i)‖ * ‖y i‖) * 1 :=
          mul_le_mul hweak_le hy'_norm (_root_.norm_nonneg _) (hnonneg_sup n lam x y)
      _ = ⨆ g : Metric.closedBall (0 : WeightedHolomorphic v ℂ) 1,
            ∑ i : Fin n, ‖lam i‖ * v (x i) * ‖g.1 (x i)‖ * ‖y i‖ := mul_one _
  · obtain ⟨n₀, lam₀, x₀, y₀, h₀⟩ := exists_isMoleculeRep γ
    rw [chevetSapharNorm_def]
    refine le_csInf ⟨_, n₀, lam₀, x₀, y₀, h₀, rfl⟩ ?_
    rintro _ ⟨n, lam, x, y, h, rfl⟩
    have hle : ⨆ g : Metric.closedBall (0 : WeightedHolomorphic v ℂ) 1,
          ∑ i : Fin n, ‖lam i‖ * v (x i) * ‖g.1 (x i)‖ * ‖y i‖ ≤
        weightedWeakSup v (holderConj ∞) lam x * ‖WithLp.toLp ∞ y‖ := by
      refine ciSup_le fun g ↦ ?_
      have hterm := sum_weighted_mul_norm_le ∞ lam x y g.1
      rw [weightedWeakSup_congr v holderConj_top]
      exact hterm.trans (mul_le_mul_of_nonneg_right
        (le_weightedWeakSup v 1 lam x (mem_closedBall_zero_iff.1 g.2)) (_root_.norm_nonneg _))
    have hinf : sInf {t : ℝ | ∃ (n : ℕ) (lam : Fin n → ℂ) (x : Fin n → U) (y : Fin n → F),
          IsMoleculeRep γ lam x y ∧
            t = ⨆ g : Metric.closedBall (0 : WeightedHolomorphic v ℂ) 1,
              ∑ i : Fin n, ‖lam i‖ * v (x i) * ‖g.1 (x i)‖ * ‖y i‖} ≤
        ⨆ g : Metric.closedBall (0 : WeightedHolomorphic v ℂ) 1,
          ∑ i : Fin n, ‖lam i‖ * v (x i) * ‖g.1 (x i)‖ * ‖y i‖ :=
      csInf_le ⟨0, by rintro _ ⟨n', lam', x', y', _, rfl⟩; exact hnonneg_sup n' lam' x' y'⟩
        ⟨n, lam, x, y, h, rfl⟩
    exact hinf.trans hle

end Proposition37

end Papers.arxiv_2501_15863

end
