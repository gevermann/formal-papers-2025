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

public import Papers.arxiv_2501_15863.PietschDomination

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Inclusion, Coincidence, and Maurey Extrapolation for $p$-Summing Weighted Holomorphic Maps

Inclusion monotonicity, coincidence at $p = \infty$, and Maurey extrapolation for spaces of
$p$-summing weighted holomorphic mappings.

## Main declarations

* `Papers.«arxiv-2501.15863».isWeightedHolomorphicSumming_of_le`,
  `Papers.«arxiv-2501.15863».weightedHolomorphicSumming_inclusion`, and
  `Papers.«arxiv-2501.15863».weightedHolomorphicSummingTopEquiv`: contractive inclusions
  $\Pi_p^{\mathcal{H}_v}(U, F) \hookrightarrow \Pi_q^{\mathcal{H}_v}(U, F)$ for $1 \le p \le q$
  and the isometric identification $\Pi_\infty^{\mathcal{H}_v}(U, F) \simeq_{\mathrm{li}}
  \mathcal{H}_v(U, F)$.
* `Papers.«arxiv-2501.15863».maurey_extrapolation_norm_le`,
  `Papers.«arxiv-2501.15863».maurey_extrapolation`, and
  `Papers.«arxiv-2501.15863».maurey_extrapolation_of_subset`: Maurey extrapolation theorem for
  weighted holomorphic mappings ($1 < p < q < \infty$ with
  $\Pi_q^{\mathcal{H}_v}(U, \ell_q) = \Pi_p^{\mathcal{H}_v}(U, \ell_q)$ implies
  $\Pi_q^{\mathcal{H}_v}(U, F) = \Pi_1^{\mathcal{H}_v}(U, F)$ for every complex Banach space
  $F$).

## Source correspondence

Formalizes Sections 1.5 and 1.6 (`arXiv:2501.15863v5`,
`On-p-summability__v2,_March_24_2026_.tex`):
* Proposition 1.8 (`prop-1`).
* Theorem 1.9 (`Pietsch3`).
-/

public section

noncomputable section

open Filter Metric MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal
open WeightedHolomorphicFunctions

namespace Papers.arxiv_2501_15863

section InclusionAndCoincidence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma rpow_sub_one_mul_self {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) :
    a ^ (t - 1) * a = a ^ t := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [ht.ne']
  · calc a ^ (t - 1) * a = a ^ (t - 1) * a ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = a ^ (t - 1 + 1) := (Real.rpow_add ha_pos (t - 1) 1).symm
      _ = a ^ t := by ring_nf

private lemma rpow_add_eq_mul_of_pos {a s t : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (ht : 0 < t) :
    a ^ s * a ^ t = a ^ (s + t) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [hs.ne', ht.ne', (add_pos hs ht).ne']
  · exact (Real.rpow_add ha_pos s t).symm

private lemma isWeightedHolomorphicSumming_of_lt_of_ne_top {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {U : Opens E} {v : HolomorphicWeight U}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p < q) (hq : q ≠ ∞)
    {f : WeightedHolomorphic v F} (hf : IsWeightedHolomorphicSumming p f) :
    IsWeightedHolomorphicSumming q f ∧
      weightedHolomorphicSummingNorm q f ≤ weightedHolomorphicSummingNorm p f := by
  have hp_top : p ≠ ∞ := (hpq.trans_le le_top).ne
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hp_top
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hq
  have hpq_real : p.toReal < q.toReal := ENNReal.toReal_strict_mono hq hpq
  set p₀ := p.toReal
  set q₀ := q.toReal
  have hqp_gt : 1 < q₀ / p₀ := (one_lt_div hp_pos).2 hpq_real
  have hqp_sub : 0 < q₀ / p₀ - 1 := sub_pos.2 hqp_gt
  have hqp_diff : 0 < q₀ - p₀ := sub_pos.2 hpq_real
  have hconj : Real.HolderConjugate (q₀ / (q₀ - p₀)) (q₀ / p₀) := by
    have h1 := Real.HolderConjugate.inv_one_sub_inv (div_pos hqp_diff hq_pos)
      ((div_lt_one hq_pos).2 (sub_lt_self q₀ hp_pos))
    have hinv1 : ((q₀ - p₀) / q₀)⁻¹ = q₀ / (q₀ - p₀) := inv_div _ _
    have hinv2 : (1 - (q₀ - p₀) / q₀)⁻¹ = q₀ / p₀ := by
      have : 1 - (q₀ - p₀) / q₀ = p₀ / q₀ := by field_simp [hq_pos.ne']; ring
      rw [this, inv_div]
    rwa [hinv1, hinv2] at h1
  have hbound : ∀ (n : ℕ) (lam : Fin n → ℂ) (x : Fin n → U),
      ‖WithLp.toLp q (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • f (x i))‖ ≤
        weightedHolomorphicSummingNorm p f * weightedWeakSup v q lam x := by
    intro n lam x
    let a : Fin n → ℝ := fun i ↦ ‖lam i‖ * v (x i)
    let b : Fin n → ℝ := fun i ↦ ‖f (x i)‖
    let S : ℝ := ∑ i : Fin n, (a i * b i) ^ q₀
    have ha : ∀ i, 0 ≤ a i := fun i ↦ mul_nonneg (_root_.norm_nonneg _) (v.pos (x i)).le
    have hb : ∀ i, 0 ≤ b i := fun i ↦ _root_.norm_nonneg _
    have hS_nn : 0 ≤ S :=
      Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (mul_nonneg (ha i) (hb i)) _
    have hLHS : ‖WithLp.toLp q (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • f (x i))‖ =
        S ^ (1 / q₀) := by
      rw [PiLp.norm_eq_sum hq_pos]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PiLp.toLp_apply, norm_smul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (v.pos (x i)).le]
    rw [hLHS]
    rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
    · rw [← hS0, Real.zero_rpow (one_div_ne_zero hq_pos.ne')]
      exact mul_nonneg (weightedHolomorphicSummingNorm_nonneg p f)
        (weightedWeakSup_nonneg v q lam x)
    · let β : Fin n → ℂ := fun i ↦
        (((a i ^ (q₀ / p₀ - 1) * ‖lam i‖ * b i ^ (q₀ / p₀ - 1) : ℝ)) : ℂ)
      have hβ_norm : ∀ i : Fin n, ‖β i‖ * v (x i) = a i ^ (q₀ / p₀) * b i ^ (q₀ / p₀ - 1) := by
        intro i
        have hnn : 0 ≤ a i ^ (q₀ / p₀ - 1) * ‖lam i‖ * b i ^ (q₀ / p₀ - 1) := by
          have := ha i; have := hb i; positivity
        simp only [β, Complex.norm_real, Real.norm_of_nonneg hnn]
        calc a i ^ (q₀ / p₀ - 1) * ‖lam i‖ * b i ^ (q₀ / p₀ - 1) * v (x i)
            = (a i ^ (q₀ / p₀ - 1) * a i) * b i ^ (q₀ / p₀ - 1) := by dsimp only [a]; ring
          _ = a i ^ (q₀ / p₀) * b i ^ (q₀ / p₀ - 1) := by
              rw [rpow_sub_one_mul_self (ha i) (div_pos hq_pos hp_pos)]
      have hLHS_p : ‖WithLp.toLp p (fun i : Fin n ↦ (β i * (v (x i) : ℂ)) • f (x i))‖ =
          S ^ (1 / p₀) := by
        rw [PiLp.norm_eq_sum hp_pos]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hv : ‖(v (x i) : ℂ)‖ = v (x i) := by
          rw [Complex.norm_real, Real.norm_of_nonneg (v.pos (x i)).le]
        rw [PiLp.toLp_apply, norm_smul, norm_mul, hv, hβ_norm i]
        have hmul : a i ^ (q₀ / p₀) * b i ^ (q₀ / p₀ - 1) * b i = (a i * b i) ^ (q₀ / p₀) := by
          rw [mul_assoc, rpow_sub_one_mul_self (hb i) (div_pos hq_pos hp_pos),
            ← Real.mul_rpow (ha i) (hb i)]
        rw [hmul, ← Real.rpow_mul (mul_nonneg (ha i) (hb i)), div_mul_cancel₀ _ hp_pos.ne']
      have hweak_p : weightedWeakSup v p β x ≤
          S ^ (1 / p₀ - 1 / q₀) * weightedWeakSup v q lam x := by
        refine weightedWeakSup_le v p β x fun g hg ↦ ?_
        have hsum_g :
            ∑ i : Fin n, ‖(β i * (v (x i) : ℂ)) • g (x i)‖ ^ p₀ ≤
              S ^ ((q₀ - p₀) / q₀) *
                (∑ i : Fin n, (a i * ‖g (x i)‖) ^ q₀) ^ (p₀ / q₀) := by
          have heq_g : ∀ i : Fin n, ‖(β i * (v (x i) : ℂ)) • g (x i)‖ ^ p₀ =
              (a i * b i) ^ (q₀ - p₀) * (a i * ‖g (x i)‖) ^ p₀ := by
            intro i
            have hv : ‖(v (x i) : ℂ)‖ = v (x i) := by
              rw [Complex.norm_real, Real.norm_of_nonneg (v.pos (x i)).le]
            rw [norm_smul, norm_mul, hv, hβ_norm i]
            have h1 : 0 ≤ a i ^ (q₀ / p₀) * b i ^ (q₀ / p₀ - 1) := by
              have := ha i; have := hb i; positivity
            rw [Real.mul_rpow h1 (_root_.norm_nonneg _),
              Real.mul_rpow (Real.rpow_nonneg (ha i) _) (Real.rpow_nonneg (hb i) _),
              ← Real.rpow_mul (ha i), ← Real.rpow_mul (hb i), div_mul_cancel₀ _ hp_pos.ne',
              sub_mul, div_mul_cancel₀ _ hp_pos.ne', one_mul,
              Real.mul_rpow (ha i) (hb i), Real.mul_rpow (ha i) (_root_.norm_nonneg _)]
            have ha_pow : a i ^ q₀ = a i ^ (q₀ - p₀) * a i ^ p₀ := by
              rw [rpow_add_eq_mul_of_pos (ha i) hqp_diff hp_pos, sub_add_cancel]
            rw [ha_pow]
            ring
          simp_rw [heq_g]
          have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) hconj
            (fun i _ ↦ Real.rpow_nonneg (mul_nonneg (ha i) (hb i)) (q₀ - p₀))
            (fun i _ ↦ Real.rpow_nonneg (mul_nonneg (ha i) (_root_.norm_nonneg (g (x i)))) p₀)
          refine hholder.trans_eq ?_
          congr 1
          · have h1 : (∑ i : Fin n, ((a i * b i) ^ (q₀ - p₀)) ^ (q₀ / (q₀ - p₀))) = S := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← Real.rpow_mul (mul_nonneg (ha i) (hb i)),
                mul_div_cancel₀ _ hqp_diff.ne']
            rw [h1, one_div_div]
          · have h2 : (∑ i : Fin n, ((a i * ‖g (x i)‖) ^ p₀) ^ (q₀ / p₀)) =
                ∑ i : Fin n, (a i * ‖g (x i)‖) ^ q₀ := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← Real.rpow_mul (mul_nonneg (ha i) (_root_.norm_nonneg _)),
                mul_div_cancel₀ _ hp_pos.ne']
            rw [h2, one_div_div]
        have hnorm_g_q : (∑ i : Fin n, (a i * ‖g (x i)‖) ^ q₀) ^ (1 / q₀) ≤
            weightedWeakSup v q lam x := by
          have hle := le_weightedWeakSup v q lam x hg
          rw [PiLp.norm_eq_sum hq_pos] at hle
          refine le_trans (le_of_eq ?_) hle
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [PiLp.toLp_apply, norm_smul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (v.pos (x i)).le]
        have hg_nn : 0 ≤ ∑ i : Fin n, (a i * ‖g (x i)‖) ^ q₀ :=
          Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (mul_nonneg (ha i) (_root_.norm_nonneg _)) _
        rw [PiLp.norm_eq_sum hp_pos]
        have hLHS_g : (∑ i : Fin n, ‖(WithLp.toLp p (fun j : Fin n ↦
            (β j * (v (x j) : ℂ)) • g (x j))).ofLp i‖ ^ p₀) ^ (1 / p₀) =
            (∑ i : Fin n, ‖(β i * (v (x i) : ℂ)) • g (x i)‖ ^ p₀) ^ (1 / p₀) := rfl
        rw [hLHS_g]
        calc (∑ i : Fin n, ‖(β i * (v (x i) : ℂ)) • g (x i)‖ ^ p₀) ^ (1 / p₀)
            ≤ (S ^ ((q₀ - p₀) / q₀) *
                (∑ i : Fin n, (a i * ‖g (x i)‖) ^ q₀) ^ (p₀ / q₀)) ^ (1 / p₀) :=
              Real.rpow_le_rpow
                (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) _)
                hsum_g (one_div_nonneg.2 hp_pos.le)
          _ = (S ^ ((q₀ - p₀) / q₀)) ^ (1 / p₀) *
                ((∑ i : Fin n, (a i * ‖g (x i)‖) ^ q₀) ^ (p₀ / q₀)) ^ (1 / p₀) :=
              Real.mul_rpow (Real.rpow_nonneg hS_nn _) (Real.rpow_nonneg hg_nn _)
          _ = S ^ (1 / p₀ - 1 / q₀) * (∑ i : Fin n, (a i * ‖g (x i)‖) ^ q₀) ^ (1 / q₀) := by
              rw [← Real.rpow_mul hS_nn, ← Real.rpow_mul hg_nn]
              have he1 : (q₀ - p₀) / q₀ * (1 / p₀) = 1 / p₀ - 1 / q₀ := by
                field_simp [hp_pos.ne', hq_pos.ne']
              have he2 : p₀ / q₀ * (1 / p₀) = 1 / q₀ := by
                field_simp [hp_pos.ne', hq_pos.ne']
              rw [he1, he2]
          _ ≤ S ^ (1 / p₀ - 1 / q₀) * weightedWeakSup v q lam x :=
              mul_le_mul_of_nonneg_left hnorm_g_q (Real.rpow_nonneg hS_nn _)
      have hineq := norm_toLp_le_weightedHolomorphicSummingNorm hf β x
      rw [hLHS_p] at hineq
      have hcomb : S ^ (1 / q₀) * S ^ (1 / p₀ - 1 / q₀) ≤
          (weightedHolomorphicSummingNorm p f * weightedWeakSup v q lam x) *
            S ^ (1 / p₀ - 1 / q₀) := by
        have hpow : S ^ (1 / q₀) * S ^ (1 / p₀ - 1 / q₀) = S ^ (1 / p₀) := by
          rw [← Real.rpow_add hS_pos]; congr 1; ring
        calc S ^ (1 / q₀) * S ^ (1 / p₀ - 1 / q₀) = S ^ (1 / p₀) := hpow
          _ ≤ weightedHolomorphicSummingNorm p f * weightedWeakSup v p β x := hineq
          _ ≤ weightedHolomorphicSummingNorm p f *
                (S ^ (1 / p₀ - 1 / q₀) * weightedWeakSup v q lam x) :=
              mul_le_mul_of_nonneg_left hweak_p (weightedHolomorphicSummingNorm_nonneg p f)
          _ = (weightedHolomorphicSummingNorm p f * weightedWeakSup v q lam x) *
                S ^ (1 / p₀ - 1 / q₀) := by ring
      exact le_of_mul_le_mul_right hcomb (Real.rpow_pos_of_pos hS_pos _)
  exact ⟨isWeightedHolomorphicSumming_of_bound q (weightedHolomorphicSummingNorm_nonneg p f) hbound,
    weightedHolomorphicSummingNorm_le q (weightedHolomorphicSummingNorm_nonneg p f) hbound⟩

/-- Inclusion and norm monotonicity of spaces of $p$-summing weighted holomorphic mappings:
if $1 \le p \le q \le \infty$ and $f$ is $p$-summing weighted holomorphic, then $f$ is $q$-summing
weighted holomorphic with $\pi_q^{\mathcal{H}_v}(f) \le \pi_p^{\mathcal{H}_v}(f)$. -/
theorem isWeightedHolomorphicSumming_of_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Opens E} {v : HolomorphicWeight U} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) {f : WeightedHolomorphic v F} (hf : IsWeightedHolomorphicSumming p f) :
    IsWeightedHolomorphicSumming q f ∧
      weightedHolomorphicSummingNorm q f ≤ weightedHolomorphicSummingNorm p f := by
  rcases eq_or_lt_of_le hpq with rfl | hpq_lt
  · exact ⟨hf, le_rfl⟩
  · rcases eq_or_ne q ∞ with rfl | hq
    · exact ⟨isWeightedHolomorphicSumming_top f,
        (weightedHolomorphicSummingNorm_top f).le.trans (norm_le_weightedHolomorphicSummingNorm hf)⟩
    · exact isWeightedHolomorphicSumming_of_lt_of_ne_top hpq_lt hq hf

/-- Continuous linear inclusion map
$\Pi_p^{\mathcal{H}_v}(U, F) \hookrightarrow \Pi_q^{\mathcal{H}_v}(U, F)$ for $1 \le p \le q$,
having operator norm at most $1$. -/
def weightedHolomorphicSumming_inclusion {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) :
    WeightedHolomorphicSumming v F p →L[ℂ] WeightedHolomorphicSumming v F q :=
  LinearMap.mkContinuous
    { toFun f := ⟨f.toWeightedHolomorphic, (isWeightedHolomorphicSumming_of_le hpq f.isSumming).1⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    1 fun f ↦ by
      rw [one_mul]
      exact (isWeightedHolomorphicSumming_of_le hpq f.isSumming).2

@[simp]
theorem weightedHolomorphicSumming_inclusion_apply {U : Opens E} (v : HolomorphicWeight U)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) (f : WeightedHolomorphicSumming v F p) :
    (weightedHolomorphicSumming_inclusion v F hpq f).toWeightedHolomorphic =
      f.toWeightedHolomorphic := by
  simp [weightedHolomorphicSumming_inclusion]

/-- The inclusion $\Pi_p^{\mathcal{H}_v}(U, F) \hookrightarrow \Pi_q^{\mathcal{H}_v}(U, F)$ is
a contraction for $1 \le p \le q$. -/
theorem norm_weightedHolomorphicSumming_inclusion_le {U : Opens E} (v : HolomorphicWeight U)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) :
    ‖weightedHolomorphicSumming_inclusion v F hpq‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Isometric linear isomorphism $\Pi_\infty^{\mathcal{H}_v}(U, F) \simeq_{\mathrm{li}}
\mathcal{H}_v(U, F)$. -/
def weightedHolomorphicSummingTopEquiv {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] :
    WeightedHolomorphicSumming v F ∞ ≃ₗᵢ[ℂ] WeightedHolomorphic v F where
  toFun f := f.toWeightedHolomorphic
  invFun f := ⟨f, isWeightedHolomorphicSumming_top f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    rw [WeightedHolomorphicSumming.norm_def, weightedHolomorphicSummingNorm_top]
    rfl

@[simp]
theorem weightedHolomorphicSummingTopEquiv_apply {U : Opens E} (v : HolomorphicWeight U)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : WeightedHolomorphicSumming v F ∞) :
    weightedHolomorphicSummingTopEquiv v F f = f.toWeightedHolomorphic := by
  rfl

@[simp]
theorem weightedHolomorphicSummingTopEquiv_symm_apply {U : Opens E} (v : HolomorphicWeight U)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] (f : WeightedHolomorphic v F) :
    ((weightedHolomorphicSummingTopEquiv v F).symm f).toWeightedHolomorphic = f := by
  rfl

/-- Postcomposition with a continuous linear operator preserves $p$-summability of weighted
holomorphic mappings and scales the $p$-summing norm by at most the operator norm. -/
theorem isWeightedHolomorphicSumming_postcomp {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {U : Opens E} {v : HolomorphicWeight U} {p : ℝ≥0∞} [Fact (1 ≤ p)] (T : F →L[ℂ] G)
    {f : WeightedHolomorphic v F} (hf : IsWeightedHolomorphicSumming p f) :
    IsWeightedHolomorphicSumming p (postcomp T f) ∧
      weightedHolomorphicSummingNorm p (postcomp T f) ≤
        ‖T‖ * weightedHolomorphicSummingNorm p f := by
  have hC : 0 ≤ ‖T‖ * weightedHolomorphicSummingNorm p f :=
    mul_nonneg (_root_.norm_nonneg T) (weightedHolomorphicSummingNorm_nonneg p f)
  have hbound : ∀ (n : ℕ) (lam : Fin n → ℂ) (x : Fin n → U),
      ‖WithLp.toLp p (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • (postcomp T f) (x i))‖ ≤
        (‖T‖ * weightedHolomorphicSummingNorm p f) * weightedWeakSup v p lam x := by
    intro n lam x
    have hmono :
        ‖WithLp.toLp p (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • (postcomp T f) (x i))‖ ≤
          ‖WithLp.toLp p (fun i : Fin n ↦
            ‖T‖ • ((lam i * (v (x i) : ℂ)) • f (x i)))‖ := by
      refine PiLp.norm_mono fun i ↦ ?_
      rw [PiLp.toLp_apply, PiLp.toLp_apply]
      calc ‖(lam i * (v (x i) : ℂ)) • (postcomp T f) (x i)‖
          = ‖lam i * (v (x i) : ℂ)‖ * ‖T (f (x i))‖ := by rw [postcomp_apply, norm_smul]
        _ ≤ ‖lam i * (v (x i) : ℂ)‖ * (‖T‖ * ‖f (x i)‖) :=
            mul_le_mul_of_nonneg_left (T.le_opNorm _) (_root_.norm_nonneg _)
        _ = ‖T‖ * (‖lam i * (v (x i) : ℂ)‖ * ‖f (x i)‖) := by ring
        _ = ‖‖T‖ • ((lam i * (v (x i) : ℂ)) • f (x i))‖ := by
            simp only [norm_smul, norm_norm]
    have hsmul :
        ‖WithLp.toLp p (fun i : Fin n ↦ ‖T‖ • ((lam i * (v (x i) : ℂ)) • f (x i)))‖ =
          ‖T‖ * ‖WithLp.toLp p (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • f (x i))‖ := by
      have heq : (WithLp.toLp p (fun i : Fin n ↦ ‖T‖ • ((lam i * (v (x i) : ℂ)) • f (x i)))) =
          ‖T‖ • WithLp.toLp p (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • f (x i)) := rfl
      rw [heq, norm_smul, Real.norm_of_nonneg (_root_.norm_nonneg T)]
    calc ‖WithLp.toLp p (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • (postcomp T f) (x i))‖
        ≤ ‖T‖ * ‖WithLp.toLp p (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • f (x i))‖ :=
          hmono.trans hsmul.le
      _ ≤ ‖T‖ * (weightedHolomorphicSummingNorm p f * weightedWeakSup v p lam x) :=
          mul_le_mul_of_nonneg_left (norm_toLp_le_weightedHolomorphicSummingNorm hf lam x)
            (_root_.norm_nonneg T)
      _ = (‖T‖ * weightedHolomorphicSummingNorm p f) * weightedWeakSup v p lam x := by ring
  exact ⟨isWeightedHolomorphicSumming_of_bound p hC hbound,
    weightedHolomorphicSummingNorm_le p hC hbound⟩

end InclusionAndCoincidence

section MaureyExtrapolation

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private def pietschLpMap {U : Opens E} (v : HolomorphicWeight U) (r : ℝ≥0∞) [Fact (1 ≤ r)]
    (μ : Measure (predualBall v)) [IsProbabilityMeasure μ] :
    WeightedHolomorphic v (Lp ℂ r μ) :=
  postcomp (ContinuousMap.toLp r μ ℂ) (canonicalContinuousMap v)

private lemma norm_pietschLpMap_eq {U : Opens E} (v : HolomorphicWeight U) {r : ℝ≥0∞}
    [Fact (1 ≤ r)] (hr : r ≠ ∞) (μ : Measure (predualBall v)) [IsProbabilityMeasure μ]
    (x : U) :
    ‖pietschLpMap v r μ x‖ =
      (∫ φ : predualBall v, ‖predualBallToFunction v φ x‖ ^ r.toReal ∂μ) ^ (1 / r.toReal) := by
  have hr0 : r ≠ 0 := (one_pos.trans_le Fact.out).ne'
  have hmem : MemLp (fun φ : predualBall v ↦ canonicalContinuousMap v x φ) r μ :=
    ContinuousMap.memLp (p := r) μ ℂ (canonicalContinuousMap v x)
  have hint_nn : 0 ≤ (∫ φ : predualBall v, ‖canonicalContinuousMap v x φ‖ ^ r.toReal ∂μ) ^
      r.toReal⁻¹ :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _
  rw [pietschLpMap, postcomp_apply, Lp.norm_def,
    eLpNorm_congr_ae (ContinuousMap.coeFn_toLp μ (canonicalContinuousMap v x)),
    hmem.eLpNorm_eq_integral_rpow_norm hr0 hr, ENNReal.toReal_ofReal hint_nn, one_div]
  simp_rw [canonicalContinuousMap_apply_apply]

private lemma norm_pietschLpMap_le_inv {U : Opens E} (v : HolomorphicWeight U) {r : ℝ≥0∞}
    [Fact (1 ≤ r)] (hr : r ≠ ∞) (μ : Measure (predualBall v)) [IsProbabilityMeasure μ]
    (x : U) : ‖pietschLpMap v r μ x‖ ≤ (v x)⁻¹ := by
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hr
  rw [norm_pietschLpMap_eq v hr μ x]
  have hmem : MemLp (fun φ : predualBall v ↦ canonicalContinuousMap v x φ) r μ :=
    ContinuousMap.memLp (p := r) μ ℂ (canonicalContinuousMap v x)
  have hint : Integrable (fun φ : predualBall v ↦ ‖predualBallToFunction v φ x‖ ^ r.toReal) μ := by
    simpa only [canonicalContinuousMap_apply_apply] using hmem.integrable_norm_rpow
      (one_pos.trans_le Fact.out).ne' hr
  have hvpos : 0 < v x := v.pos x
  have hpt : ∀ φ : predualBall v,
      ‖predualBallToFunction v φ x‖ ^ r.toReal ≤ ((v x)⁻¹) ^ r.toReal := by
    intro φ
    refine Real.rpow_le_rpow (_root_.norm_nonneg _) ?_ hr_pos.le
    calc ‖predualBallToFunction v φ x‖
        = (v x)⁻¹ * (v x * ‖predualBallToFunction v φ x‖) := by field_simp [hvpos.ne']
      _ ≤ (v x)⁻¹ * ‖predualBallToFunction v φ‖ :=
          mul_le_mul_of_nonneg_left ((predualBallToFunction v φ).weighted_norm_apply_le x)
            (inv_nonneg.2 hvpos.le)
      _ ≤ (v x)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (norm_predualBallToFunction_le v φ) (inv_nonneg.2 hvpos.le)
      _ = (v x)⁻¹ := mul_one _
  have hmono : ∫ φ : predualBall v, ‖predualBallToFunction v φ x‖ ^ r.toReal ∂μ ≤
      ((v x)⁻¹) ^ r.toReal := by
    calc ∫ φ : predualBall v, ‖predualBallToFunction v φ x‖ ^ r.toReal ∂μ
        ≤ ∫ _ : predualBall v, ((v x)⁻¹) ^ r.toReal ∂μ :=
          integral_mono hint (integrable_const _) hpt
      _ = ((v x)⁻¹) ^ r.toReal := by simp
  calc (∫ φ : predualBall v, ‖predualBallToFunction v φ x‖ ^ r.toReal ∂μ) ^ (1 / r.toReal)
      ≤ (((v x)⁻¹) ^ r.toReal) ^ (1 / r.toReal) :=
        Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hmono (one_div_nonneg.2 hr_pos.le)
    _ = (v x)⁻¹ := by
        rw [← Real.rpow_mul (inv_nonneg.2 hvpos.le), mul_one_div_cancel hr_pos.ne', Real.rpow_one]

private lemma pietschLpMap_summing_self {U : Opens E} (v : HolomorphicWeight U) {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (hq : q ≠ ∞) (μ : Measure (predualBall v)) [IsProbabilityMeasure μ] :
    IsWeightedHolomorphicSumming q (pietschLpMap v q μ) ∧
      weightedHolomorphicSummingNorm q (pietschLpMap v q μ) ≤ 1 := by
  refine pietsch_domination_of_measure hq zero_le_one μ fun x ↦ ?_
  rw [one_mul, norm_pietschLpMap_eq v hq μ x]

private lemma exists_lp_quotient_of_simpleFunc {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq1 : 1 < q)
    (hq : q ≠ ∞) {n : ℕ} (s : Fin n → Lp.simpleFunc ℂ q μ) :
    ∃ Q : Lp ℂ q μ →L[ℂ] lp (fun _ : ℕ ↦ ℂ) q,
      ‖Q‖ ≤ 1 ∧ ∀ i : Fin n, ‖Q (s i : Lp ℂ q μ)‖ = ‖(s i : Lp ℂ q μ)‖ := by
  classical
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hq
  have hq1_real : 1 < q.toReal := by
    simpa using ENNReal.toReal_strict_mono hq hq1
  have hq'1 : 0 < 1 - 1 / q.toReal := sub_pos.2 ((div_lt_one hq_pos).2 hq1_real)
  have hconj : Real.HolderConjugate q.toReal (1 - 1 / q.toReal)⁻¹ := by
    have h := Real.HolderConjugate.inv_one_sub_inv (one_div_pos.2 hq_pos)
      ((div_lt_one hq_pos).2 hq1_real)
    simpa [one_div_div] using h
  set q₀ := q.toReal
  set q' := (1 - 1 / q₀)⁻¹
  let g : Fin n → SimpleFunc α ℂ := fun i ↦ Lp.simpleFunc.toSimpleFunc (s i)
  let Φ : α → Fin n → ℂ := fun φ i ↦ g i φ
  let T : Finset (Fin n → ℂ) := Fintype.piFinset fun i ↦ (g i).range
  have hΦ_mem : ∀ φ : α, Φ φ ∈ T := fun φ ↦
    Fintype.mem_piFinset.2 fun i ↦ (g i).mem_range_self φ
  have hΦ_meas : ∀ y : Fin n → ℂ, MeasurableSet (Φ ⁻¹' {y}) := by
    intro y
    have heq : Φ ⁻¹' {y} = ⋂ i : Fin n, g i ⁻¹' {y i} := by
      ext φ; simp [Φ, funext_iff]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ (g i).measurableSet_fiber (y i)
  let Tpos : Finset (Fin n → ℂ) := T.filter fun y ↦ 0 < μ (Φ ⁻¹' {y})
  let m : ℕ := Tpos.card
  let e : Fin m ≃ Tpos := (Finset.equivFin Tpos).symm
  let B : Fin m → Set α := fun k ↦ Φ ⁻¹' {(e k).1}
  have hB_meas : ∀ k : Fin m, MeasurableSet (B k) := fun k ↦ hΦ_meas (e k).1
  have hB_pos : ∀ k : Fin m, 0 < μ (B k) := fun k ↦ (Finset.mem_filter.1 (e k).2).2
  have hB_lt_top : ∀ k : Fin m, μ (B k) < ∞ := fun k ↦
    (measure_mono (Set.subset_univ _)).trans_lt (measure_lt_top μ Set.univ)
  have hB_real_pos : ∀ k : Fin m, 0 < μ.real (B k) := fun k ↦
    ENNReal.toReal_pos (hB_pos k).ne' (hB_lt_top k).ne
  have hB_disj : Pairwise fun k₁ k₂ ↦ Disjoint (B k₁) (B k₂) := by
    intro k₁ k₂ hk
    rw [Set.disjoint_left]
    intro φ h₁ h₂
    have hval : (e k₁).1 = (e k₂).1 := by
      have h₁' : Φ φ = (e k₁).1 := h₁
      have h₂' : Φ φ = (e k₂).1 := h₂
      exact h₁'.symm.trans h₂'
    exact hk (e.injective (Subtype.ext hval))
  let w : Fin m → ℂ := fun k ↦ ((μ.real (B k) ^ (1 / q₀ - 1) : ℝ) : ℂ)
  let qFun (ψ : Lp ℂ q μ) : ℕ → ℂ := fun k ↦
    if hk : k < m then w ⟨k, hk⟩ * ∫ φ in B ⟨k, hk⟩, ψ φ ∂μ else 0
  have hqFun_mem : ∀ ψ : Lp ℂ q μ, Memℓp (qFun ψ) q := by
    intro ψ
    refine memℓp_gen ?_
    refine summable_of_ne_finset_zero (s := Finset.range m) fun k hk ↦ ?_
    have hkn : ¬k < m := by simpa [Finset.mem_range] using hk
    dsimp only [qFun]
    rw [dite_eq_right hkn, norm_zero, Real.zero_rpow hq_pos.ne']
  have hQ_bound : ∀ ψ : Lp ℂ q μ,
      ‖(⟨qFun ψ, hqFun_mem ψ⟩ : lp (fun _ : ℕ ↦ ℂ) q)‖ ≤ ‖ψ‖ := by
    intro ψ
    have hq_nn : 0 ≤ ‖(⟨qFun ψ, hqFun_mem ψ⟩ : lp (fun _ : ℕ ↦ ℂ) q)‖ := lp.norm_nonneg' _
    have hpow_le :
        ‖(⟨qFun ψ, hqFun_mem ψ⟩ : lp (fun _ : ℕ ↦ ℂ) q)‖ ^ q₀ ≤ ‖ψ‖ ^ q₀ := by
      rw [lp.norm_rpow_eq_tsum hq_pos]
      have htsum :
          ∑' k : ℕ, ‖qFun ψ k‖ ^ q₀ = ∑ k ∈ Finset.range m, ‖qFun ψ k‖ ^ q₀ := by
        refine tsum_eq_sum fun k hk ↦ ?_
        have hkn : ¬k < m := by simpa [Finset.mem_range] using hk
        dsimp only [qFun]
        rw [dite_eq_right hkn, norm_zero, Real.zero_rpow hq_pos.ne']
      rw [htsum]
      have hfin_eq :
          ∑ k ∈ Finset.range m, ‖qFun ψ k‖ ^ q₀ = ∑ k : Fin m, ‖qFun ψ k.1‖ ^ q₀ := by
        rw [← Fin.sum_univ_eq_sum_range]
      rw [hfin_eq]
      have hterm : ∀ k : Fin m, ‖qFun ψ k.1‖ ^ q₀ ≤ ∫ φ in B k, ‖ψ φ‖ ^ q₀ ∂μ := by
        intro k
        have hqFun_k : qFun ψ k.1 = w k * ∫ φ in B k, ψ φ ∂μ := by simp [qFun, k.2]
        have hwnn : 0 ≤ μ.real (B k) ^ (1 / q₀ - 1) :=
          Real.rpow_nonneg (measureReal_nonneg) _
        have hnorm_k : ‖qFun ψ k.1‖ =
            μ.real (B k) ^ (1 / q₀ - 1) * ‖∫ φ in B k, ψ φ ∂μ‖ := by
          rw [hqFun_k, norm_mul, Complex.norm_real, Real.norm_of_nonneg hwnn]
        have hint_le : ‖∫ φ in B k, ψ φ ∂μ‖ ≤
            (∫ φ in B k, ‖ψ φ‖ ^ q₀ ∂μ) ^ (1 / q₀) *
              (μ.real (B k)) ^ (1 - 1 / q₀) := by
          have hmem_ψ : MemLp (fun φ ↦ ‖ψ φ‖) (ENNReal.ofReal q₀) (μ.restrict (B k)) := by
            rw [ENNReal.ofReal_toReal hq]
            exact (Lp.memLp ψ).norm.mono_measure Measure.restrict_le_self
          have : IsFiniteMeasure (μ.restrict (B k)) := ⟨by simp [hB_lt_top k]⟩
          have hmem_one : MemLp (fun _ : α ↦ (1 : ℝ)) (ENNReal.ofReal q') (μ.restrict (B k)) :=
            memLp_const 1
          have hhol := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
            (ae_of_all _ fun _ ↦ _root_.norm_nonneg _) (ae_of_all _ fun _ ↦ zero_le_one)
            hmem_ψ hmem_one
          have h_one_int : (∫ _ in B k, (1 : ℝ) ^ q' ∂μ) ^ (1 / q') =
              (μ.real (B k)) ^ (1 - 1 / q₀) := by
            simp only [Real.one_rpow, integral_const, MeasurableSet.univ,
              measureReal_restrict_apply, Set.univ_inter, smul_eq_mul, mul_one, q']
            rw [one_div, inv_inv]
          calc ‖∫ φ in B k, ψ φ ∂μ‖
              ≤ ∫ φ in B k, ‖ψ φ‖ ∂μ := norm_integral_le_integral_norm _
            _ = ∫ φ in B k, ‖ψ φ‖ * 1 ∂μ := by simp_rw [mul_one]
            _ ≤ (∫ φ in B k, ‖ψ φ‖ ^ q₀ ∂μ) ^ (1 / q₀) *
                  (∫ _ in B k, (1 : ℝ) ^ q' ∂μ) ^ (1 / q') := hhol
            _ = (∫ φ in B k, ‖ψ φ‖ ^ q₀ ∂μ) ^ (1 / q₀) *
                  (μ.real (B k)) ^ (1 - 1 / q₀) := by rw [h_one_int]
        have hle_rpow : ‖qFun ψ k.1‖ ≤ (∫ φ in B k, ‖ψ φ‖ ^ q₀ ∂μ) ^ (1 / q₀) := by
          calc ‖qFun ψ k.1‖
              = μ.real (B k) ^ (1 / q₀ - 1) * ‖∫ φ in B k, ψ φ ∂μ‖ := hnorm_k
            _ ≤ μ.real (B k) ^ (1 / q₀ - 1) *
                  ((∫ φ in B k, ‖ψ φ‖ ^ q₀ ∂μ) ^ (1 / q₀) *
                    (μ.real (B k)) ^ (1 - 1 / q₀)) :=
                mul_le_mul_of_nonneg_left hint_le hwnn
            _ = (μ.real (B k) ^ (1 / q₀ - 1) * (μ.real (B k)) ^ (1 - 1 / q₀)) *
                  (∫ φ in B k, ‖ψ φ‖ ^ q₀ ∂μ) ^ (1 / q₀) := by ring
            _ = 1 * (∫ φ in B k, ‖ψ φ‖ ^ q₀ ∂μ) ^ (1 / q₀) := by
                rw [← Real.rpow_add (hB_real_pos k), sub_add_sub_cancel, sub_self,
                  Real.rpow_zero]
            _ = (∫ φ in B k, ‖ψ φ‖ ^ q₀ ∂μ) ^ (1 / q₀) := one_mul _
        calc ‖qFun ψ k.1‖ ^ q₀
            ≤ ((∫ φ in B k, ‖ψ φ‖ ^ q₀ ∂μ) ^ (1 / q₀)) ^ q₀ :=
              Real.rpow_le_rpow (_root_.norm_nonneg _) hle_rpow hq_pos.le
          _ = ∫ φ in B k, ‖ψ φ‖ ^ q₀ ∂μ := by
              rw [← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
                one_div_mul_cancel hq_pos.ne', Real.rpow_one]
      have hint_all : Integrable (fun φ : α ↦ ‖ψ φ‖ ^ q₀) μ :=
        (Lp.memLp ψ).integrable_norm_rpow (one_pos.trans_le Fact.out).ne' hq
      have hψ_norm : ‖ψ‖ ^ q₀ = ∫ φ : α, ‖ψ φ‖ ^ q₀ ∂μ := by
        have hnn : 0 ≤ (∫ φ : α, ‖ψ φ‖ ^ q₀ ∂μ) ^ q₀⁻¹ :=
          Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _
        rw [Lp.norm_def, (Lp.memLp ψ).eLpNorm_eq_integral_rpow_norm
          (one_pos.trans_le Fact.out).ne' hq, ENNReal.toReal_ofReal hnn,
          ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
          inv_mul_cancel₀ hq_pos.ne', Real.rpow_one]
      calc ∑ k : Fin m, ‖qFun ψ k.1‖ ^ q₀
          ≤ ∑ k : Fin m, ∫ φ in B k, ‖ψ φ‖ ^ q₀ ∂μ := Finset.sum_le_sum fun k _ ↦ hterm k
        _ = ∫ φ in ⋃ k : Fin m, B k, ‖ψ φ‖ ^ q₀ ∂μ :=
            (integral_iUnion_fintype hB_meas hB_disj fun k ↦ hint_all.integrableOn).symm
        _ ≤ ∫ φ in Set.univ, ‖ψ φ‖ ^ q₀ ∂μ :=
            setIntegral_mono_set hint_all.integrableOn (ae_of_all _ fun _ ↦ by positivity)
              (ae_of_all _ fun _ _ ↦ trivial)
        _ = ‖ψ‖ ^ q₀ := by rw [setIntegral_univ, hψ_norm]
    exact (Real.rpow_le_rpow_iff hq_nn (_root_.norm_nonneg ψ) hq_pos).1 hpow_le
  have hqFun_add : ∀ ψ₁ ψ₂ : Lp ℂ q μ, qFun (ψ₁ + ψ₂) = qFun ψ₁ + qFun ψ₂ := by
    intro ψ₁ ψ₂
    ext k
    by_cases hk : k < m
    · have hint₁ : IntegrableOn (ψ₁ : α → ℂ) (B ⟨k, hk⟩) μ :=
        ((Lp.memLp ψ₁).integrable Fact.out).integrableOn
      have hint₂ : IntegrableOn (ψ₂ : α → ℂ) (B ⟨k, hk⟩) μ :=
        ((Lp.memLp ψ₂).integrable Fact.out).integrableOn
      have hcongr : ∫ φ in B ⟨k, hk⟩, (ψ₁ + ψ₂ : Lp ℂ q μ) φ ∂μ =
          ∫ φ in B ⟨k, hk⟩, ψ₁ φ + ψ₂ φ ∂μ := by
        refine setIntegral_congr_ae (hB_meas ⟨k, hk⟩) ?_
        filter_upwards [Lp.coeFn_add ψ₁ ψ₂] with φ hφ _
        exact hφ
      have h1 : qFun (ψ₁ + ψ₂) k = w ⟨k, hk⟩ * ∫ φ in B ⟨k, hk⟩, (ψ₁ + ψ₂) φ ∂μ := by
        simp [qFun, hk]
      have h2 : qFun ψ₁ k = w ⟨k, hk⟩ * ∫ φ in B ⟨k, hk⟩, ψ₁ φ ∂μ := by simp [qFun, hk]
      have h3 : qFun ψ₂ k = w ⟨k, hk⟩ * ∫ φ in B ⟨k, hk⟩, ψ₂ φ ∂μ := by simp [qFun, hk]
      rw [Pi.add_apply, h1, h2, h3, hcongr, integral_add hint₁ hint₂, mul_add]
    · simp [qFun, hk]
  have hqFun_smul : ∀ (c : ℂ) (ψ : Lp ℂ q μ), qFun (c • ψ) = c • qFun ψ := by
    intro c ψ
    ext k
    by_cases hk : k < m
    · have hcongr : ∫ φ in B ⟨k, hk⟩, (c • ψ : Lp ℂ q μ) φ ∂μ =
          ∫ φ in B ⟨k, hk⟩, c • ψ φ ∂μ := by
        refine setIntegral_congr_ae (hB_meas ⟨k, hk⟩) ?_
        filter_upwards [Lp.coeFn_smul c ψ] with φ hφ _
        exact hφ
      have h1 : qFun (c • ψ) k = w ⟨k, hk⟩ * ∫ φ in B ⟨k, hk⟩, (c • ψ) φ ∂μ := by
        simp [qFun, hk]
      have h2 : qFun ψ k = w ⟨k, hk⟩ * ∫ φ in B ⟨k, hk⟩, ψ φ ∂μ := by simp [qFun, hk]
      rw [Pi.smul_apply, h1, h2, hcongr, integral_smul, smul_eq_mul, smul_eq_mul]
      ring
    · simp [qFun, hk]
  let Q : Lp ℂ q μ →L[ℂ] lp (fun _ : ℕ ↦ ℂ) q :=
    LinearMap.mkContinuous
      { toFun ψ := ⟨qFun ψ, hqFun_mem ψ⟩
        map_add' ψ₁ ψ₂ := lp.ext (hqFun_add ψ₁ ψ₂)
        map_smul' c ψ := lp.ext (hqFun_smul c ψ) }
      1 fun ψ ↦ by
        rw [one_mul]
        exact hQ_bound ψ
  refine ⟨Q, LinearMap.mkContinuous_norm_le _ zero_le_one _, fun i ↦ ?_⟩
  have hs_ae : (s i : Lp ℂ q μ) =ᵐ[μ] g i := (Lp.simpleFunc.toSimpleFunc_eq_toFun (s i)).symm
  have hQ_eq : ‖Q (s i : Lp ℂ q μ)‖ ^ q₀ = ‖(s i : Lp ℂ q μ)‖ ^ q₀ := by
    change ‖(⟨qFun (s i : Lp ℂ q μ), hqFun_mem _⟩ : lp (fun _ : ℕ ↦ ℂ) q)‖ ^ q₀ = _
    rw [lp.norm_rpow_eq_tsum hq_pos]
    have htsum : ∑' k : ℕ, ‖qFun (s i : Lp ℂ q μ) k‖ ^ q₀ =
        ∑ k ∈ Finset.range m, ‖qFun (s i : Lp ℂ q μ) k‖ ^ q₀ := by
      refine tsum_eq_sum fun k hk ↦ ?_
      have hkn : ¬k < m := by simpa [Finset.mem_range] using hk
      dsimp only [qFun]
      rw [dite_eq_right hkn, norm_zero, Real.zero_rpow hq_pos.ne']
    rw [htsum, ← Fin.sum_univ_eq_sum_range]
    have hterm_eq : ∀ k : Fin m,
        ‖qFun (s i : Lp ℂ q μ) k.1‖ ^ q₀ = ∫ φ in B k, ‖g i φ‖ ^ q₀ ∂μ := by
      intro k
      have hint_si : ∫ φ in B k, (s i : Lp ℂ q μ) φ ∂μ = (μ.real (B k) : ℂ) * (e k).1 i := by
        have hcongr : ∫ φ in B k, (s i : Lp ℂ q μ) φ ∂μ = ∫ φ in B k, (e k).1 i ∂μ := by
          refine setIntegral_congr_ae (hB_meas k) ?_
          filter_upwards [hs_ae] with φ hφ hBφ
          rw [hφ]
          have hΦφ : Φ φ = (e k).1 := hBφ
          exact congrFun hΦφ i
        rw [hcongr, integral_const, measureReal_restrict_apply MeasurableSet.univ,
          Set.univ_inter, Complex.real_smul]
      have hq_k : qFun (s i : Lp ℂ q μ) k.1 =
          w k * ((μ.real (B k) : ℂ) * (e k).1 i) := by
        simp [qFun, k.2, hint_si]
      have hwnn : 0 ≤ μ.real (B k) ^ (1 / q₀ - 1) := Real.rpow_nonneg measureReal_nonneg _
      have hnorm_k : ‖qFun (s i : Lp ℂ q μ) k.1‖ =
          μ.real (B k) ^ (1 / q₀) * ‖(e k).1 i‖ := by
        rw [hq_k, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hwnn, Real.norm_of_nonneg measureReal_nonneg, ← mul_assoc,
          rpow_sub_one_mul_self measureReal_nonneg (one_div_pos.2 hq_pos)]
      have hpow_k : ‖qFun (s i : Lp ℂ q μ) k.1‖ ^ q₀ = μ.real (B k) * ‖(e k).1 i‖ ^ q₀ := by
        rw [hnorm_k, Real.mul_rpow (Real.rpow_nonneg measureReal_nonneg _) (_root_.norm_nonneg _),
          ← Real.rpow_mul measureReal_nonneg, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
      have hint_gi : ∫ φ in B k, ‖g i φ‖ ^ q₀ ∂μ = μ.real (B k) * ‖(e k).1 i‖ ^ q₀ := by
        have hcongr : ∫ φ in B k, ‖g i φ‖ ^ q₀ ∂μ = ∫ _ in B k, ‖(e k).1 i‖ ^ q₀ ∂μ := by
          refine setIntegral_congr_fun (hB_meas k) fun φ hBφ ↦ ?_
          have hΦφ : Φ φ = (e k).1 := hBφ
          exact congrArg (fun z ↦ ‖z‖ ^ q₀) (congrFun hΦφ i)
        rw [hcongr, integral_const, measureReal_restrict_apply MeasurableSet.univ,
          Set.univ_inter, smul_eq_mul]
      rw [hpow_k, hint_gi]
    simp_rw [hterm_eq]
    have hmem_gi : MemLp (g i) q μ := Lp.simpleFunc.memLp (s i)
    have hint_gi : Integrable (fun φ : α ↦ ‖g i φ‖ ^ q₀) μ :=
      hmem_gi.integrable_norm_rpow (one_pos.trans_le Fact.out).ne' hq
    have hcompl_zero : μ (Set.univ \ ⋃ k : Fin m, B k) = 0 := by
      have hsub : Set.univ \ ⋃ k : Fin m, B k ⊆ ⋃ y ∈ T \ Tpos, Φ ⁻¹' {y} := by
        intro φ hφ
        rw [Set.mem_sdiff, Set.mem_iUnion] at hφ
        refine Set.mem_iUnion₂.2 ⟨Φ φ, Finset.mem_sdiff.2 ⟨hΦ_mem φ, ?_⟩, rfl⟩
        intro hTpos
        exact hφ.2 ⟨e.symm ⟨Φ φ, hTpos⟩, by simp [B]⟩
      refine measure_mono_null hsub ?_
      refine (measure_biUnion_null_iff (T \ Tpos).countable_toSet).2 fun y hy ↦ ?_
      have hyT : y ∈ T := (Finset.mem_sdiff.1 hy).1
      have hyn : ¬0 < μ (Φ ⁻¹' {y}) := fun hpos ↦
        (Finset.mem_sdiff.1 hy).2 (Finset.mem_filter.2 ⟨hyT, hpos⟩)
      exact le_antisymm (not_lt.1 hyn) bot_le
    have hUnion_eq : ∫ φ in ⋃ k : Fin m, B k, ‖g i φ‖ ^ q₀ ∂μ = ∫ φ : α, ‖g i φ‖ ^ q₀ ∂μ := by
      calc ∫ φ in ⋃ k : Fin m, B k, ‖g i φ‖ ^ q₀ ∂μ
          = ∫ φ in Set.univ, ‖g i φ‖ ^ q₀ ∂μ := by
            refine setIntegral_congr_set (ae_iff.2 ?_)
            convert hcompl_zero using 2
            ext φ
            simp
        _ = ∫ φ : α, ‖g i φ‖ ^ q₀ ∂μ := setIntegral_univ
    have hsi_norm : ‖(s i : Lp ℂ q μ)‖ ^ q₀ = ∫ φ : α, ‖g i φ‖ ^ q₀ ∂μ := by
      have hnn : 0 ≤ (∫ φ : α, ‖g i φ‖ ^ q₀ ∂μ) ^ q₀⁻¹ :=
        Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _
      rw [Lp.norm_def, eLpNorm_congr_ae hs_ae,
        hmem_gi.eLpNorm_eq_integral_rpow_norm (one_pos.trans_le Fact.out).ne' hq,
        ENNReal.toReal_ofReal hnn, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
        inv_mul_cancel₀ hq_pos.ne', Real.rpow_one]
    rw [← integral_iUnion_fintype hB_meas hB_disj fun k ↦ hint_gi.integrableOn, hUnion_eq,
      hsi_norm]
  exact Real.rpow_left_injOn hq_pos.ne' (lp.norm_nonneg' _) (_root_.norm_nonneg _) hQ_eq

private lemma pietschLpMap_summing_of_coin {U : Opens E} (v : HolomorphicWeight U)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hpq : p < q) (hq : q ≠ ∞)
    {C : ℝ} (hC : 0 ≤ C)
    (hstep : ∀ h : WeightedHolomorphic v (lp (fun _ : ℕ ↦ ℂ) q),
      IsWeightedHolomorphicSumming q h →
        IsWeightedHolomorphicSumming p h ∧
          weightedHolomorphicSummingNorm p h ≤ C * weightedHolomorphicSummingNorm q h)
    (μ : Measure (predualBall v)) [IsProbabilityMeasure μ] :
    IsWeightedHolomorphicSumming p (pietschLpMap v q μ) ∧
      weightedHolomorphicSummingNorm p (pietschLpMap v q μ) ≤ C := by
  have hq1 : 1 < q := hp1.trans hpq
  have hfq := pietschLpMap_summing_self v hq μ
  have hbound : ∀ (n : ℕ) (lam : Fin n → ℂ) (x : Fin n → U),
      ‖WithLp.toLp p (fun i : Fin n ↦
        (lam i * (v (x i) : ℂ)) • pietschLpMap v q μ (x i))‖ ≤
        C * weightedWeakSup v p lam x := by
    intro n lam x
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let lamV : Fin n → ℝ := fun i ↦ ‖lam i‖ * v (x i)
    let K : ℝ := ‖WithLp.toLp p lamV‖
    have hK_nn : 0 ≤ K := _root_.norm_nonneg _
    let δ : ℝ := ε / (2 * (K + 1))
    have hδ : 0 < δ := div_pos hε (by positivity)
    have hdense := Lp.simpleFunc.denseRange (E := ℂ) (p := q) (μ := μ) hq
    have happrox : ∀ i : Fin n, ∃ si : Lp.simpleFunc ℂ q μ,
        ‖(si : Lp ℂ q μ) - pietschLpMap v q μ (x i)‖ < δ := by
      intro i
      obtain ⟨si, hsi⟩ := Metric.denseRange_iff.1 hdense (pietschLpMap v q μ (x i)) δ hδ
      exact ⟨si, by simpa only [dist_eq_norm, norm_sub_rev] using hsi⟩
    choose s hs_dist using happrox
    obtain ⟨Q, hQ_norm, hQ_iso⟩ := exists_lp_quotient_of_simpleFunc μ hq1 hq s
    let hQ : WeightedHolomorphic v (lp (fun _ : ℕ ↦ ℂ) q) := postcomp Q (pietschLpMap v q μ)
    have hQ_sum_q := isWeightedHolomorphicSumming_postcomp Q hfq.1
    have hQ_q_le : weightedHolomorphicSummingNorm q hQ ≤ 1 := by
      calc weightedHolomorphicSummingNorm q hQ
          ≤ ‖Q‖ * weightedHolomorphicSummingNorm q (pietschLpMap v q μ) := hQ_sum_q.2
        _ ≤ 1 * 1 := mul_le_mul hQ_norm hfq.2 (weightedHolomorphicSummingNorm_nonneg q _)
            zero_le_one
        _ = 1 := one_mul 1
    have hQ_sum_p := hstep hQ hQ_sum_q.1
    have hQ_p_le : weightedHolomorphicSummingNorm p hQ ≤ C :=
      hQ_sum_p.2.trans ((mul_le_mul_of_nonneg_left hQ_q_le hC).trans_eq (mul_one C))
    have hQ_ineq :
        ‖WithLp.toLp p (fun i : Fin n ↦
          (lam i * (v (x i) : ℂ)) • Q (pietschLpMap v q μ (x i)))‖ ≤
          C * weightedWeakSup v p lam x := by
      calc ‖WithLp.toLp p (fun i : Fin n ↦
              (lam i * (v (x i) : ℂ)) • Q (pietschLpMap v q μ (x i)))‖
          = ‖WithLp.toLp p (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • hQ (x i))‖ := by
              congr 1; ext i; simp [hQ]
        _ ≤ weightedHolomorphicSummingNorm p hQ * weightedWeakSup v p lam x :=
            norm_toLp_le_weightedHolomorphicSummingNorm hQ_sum_p.1 lam x
        _ ≤ C * weightedWeakSup v p lam x :=
            mul_le_mul_of_nonneg_right hQ_p_le (weightedWeakSup_nonneg v p lam x)
    have hpt : ∀ i : Fin n,
        ‖pietschLpMap v q μ (x i)‖ ≤ 2 * δ + ‖Q (pietschLpMap v q μ (x i))‖ := by
      intro i
      have h1 : ‖pietschLpMap v q μ (x i)‖ ≤
          ‖pietschLpMap v q μ (x i) - (s i : Lp ℂ q μ)‖ + ‖(s i : Lp ℂ q μ)‖ :=
        norm_le_norm_sub_add _ _
      have h2 : ‖(s i : Lp ℂ q μ)‖ ≤
          ‖Q (s i : Lp ℂ q μ) - Q (pietschLpMap v q μ (x i))‖ +
            ‖Q (pietschLpMap v q μ (x i))‖ := by
        rw [← hQ_iso i]
        exact norm_le_norm_sub_add _ _
      have h3 : ‖Q (s i : Lp ℂ q μ) - Q (pietschLpMap v q μ (x i))‖ ≤ δ := by
        rw [← map_sub Q]
        calc ‖Q ((s i : Lp ℂ q μ) - pietschLpMap v q μ (x i))‖
            ≤ ‖Q‖ * ‖(s i : Lp ℂ q μ) - pietschLpMap v q μ (x i)‖ := Q.le_opNorm _
          _ ≤ 1 * δ := mul_le_mul hQ_norm (hs_dist i).le (_root_.norm_nonneg _) zero_le_one
          _ = δ := one_mul δ
      have h4 : ‖pietschLpMap v q μ (x i) - (s i : Lp ℂ q μ)‖ < δ := by
        simpa [norm_sub_rev] using hs_dist i
      linarith
    let normQVec : Fin n → ℝ := fun i ↦ ‖(lam i * (v (x i) : ℂ)) • Q (pietschLpMap v q μ (x i))‖
    have hmono :
        ‖WithLp.toLp p (fun i : Fin n ↦
          (lam i * (v (x i) : ℂ)) • pietschLpMap v q μ (x i))‖ ≤
          ‖(2 * δ) • WithLp.toLp p lamV + WithLp.toLp p normQVec‖ := by
      refine PiLp.norm_mono fun i ↦ ?_
      rw [PiLp.toLp_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.toLp_apply, PiLp.toLp_apply,
        smul_eq_mul]
      have hnn : 0 ≤ (2 * δ) * lamV i + normQVec i := by
        have := (v.pos (x i)).le
        dsimp only [lamV, normQVec]
        positivity
      rw [Real.norm_of_nonneg hnn]
      have hcoord : ‖(lam i * (v (x i) : ℂ)) • pietschLpMap v q μ (x i)‖ =
          lamV i * ‖pietschLpMap v q μ (x i)‖ := by
        rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (v.pos (x i)).le]
      have hnormQ : normQVec i = lamV i * ‖Q (pietschLpMap v q μ (x i))‖ := by
        dsimp only [normQVec, lamV]
        rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (v.pos (x i)).le]
      rw [hcoord, hnormQ]
      calc lamV i * ‖pietschLpMap v q μ (x i)‖
          ≤ lamV i * (2 * δ + ‖Q (pietschLpMap v q μ (x i))‖) :=
            mul_le_mul_of_nonneg_left (hpt i) (mul_nonneg (_root_.norm_nonneg _) (v.pos (x i)).le)
        _ = (2 * δ) * lamV i + lamV i * ‖Q (pietschLpMap v q μ (x i))‖ := by ring
    have hnormQ_eq :
        ‖WithLp.toLp p normQVec‖ =
          ‖WithLp.toLp p (fun i : Fin n ↦
            (lam i * (v (x i) : ℂ)) • Q (pietschLpMap v q μ (x i)))‖ := by
      refine le_antisymm (PiLp.norm_mono fun i ↦ ?_) (PiLp.norm_mono fun i ↦ ?_) <;>
        simp [normQVec]
    have htri :
        ‖(2 * δ) • WithLp.toLp p lamV + WithLp.toLp p normQVec‖ ≤
          2 * δ * K + C * weightedWeakSup v p lam x := by
      calc ‖(2 * δ) • WithLp.toLp p lamV + WithLp.toLp p normQVec‖
          ≤ ‖(2 * δ) • WithLp.toLp p lamV‖ + ‖WithLp.toLp p normQVec‖ := norm_add_le _ _
        _ = 2 * δ * K + ‖WithLp.toLp p normQVec‖ := by
            rw [norm_smul, Real.norm_of_nonneg (mul_nonneg zero_le_two hδ.le)]
        _ ≤ 2 * δ * K + C * weightedWeakSup v p lam x := by
            rw [hnormQ_eq]
            exact add_le_add_right hQ_ineq _
    have hδK : 2 * δ * K ≤ ε := by
      dsimp only [δ]
      have hK1 : 0 < K + 1 := by linarith
      calc 2 * (ε / (2 * (K + 1))) * K = ε * (K / (K + 1)) := by field_simp [hK1.ne']
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one hK1).2 (lt_add_one K).le) hε.le
        _ = ε := mul_one ε
    linarith [hmono.trans htri]
  exact ⟨isWeightedHolomorphicSumming_of_bound p hC hbound,
    weightedHolomorphicSummingNorm_le p hC hbound⟩

private lemma littlewood_integral_le {U : Opens E} (v : HolomorphicWeight U)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hpq : p < q) (hq : q ≠ ∞)
    (ν : Measure (predualBall v)) [IsProbabilityMeasure ν] (x : U) :
    let θ : ℝ := (q.toReal - p.toReal) / (p.toReal * (q.toReal - 1))
    ‖pietschLpMap v p ν x‖ ≤
      ‖pietschLpMap v 1 ν x‖ ^ θ * ‖pietschLpMap v q ν x‖ ^ (1 - θ) := by
  have hp_top : p ≠ ∞ := (hpq.trans_le le_top).ne
  have hp1_real : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hpq_real : p.toReal < q.toReal := ENNReal.toReal_strict_mono hq hpq
  set p₀ := p.toReal
  set q₀ := q.toReal
  have hp_pos : 0 < p₀ := zero_lt_one.trans hp1_real
  have hq_pos : 0 < q₀ := hp_pos.trans hpq_real
  have hq1_pos : 0 < q₀ - 1 := sub_pos.2 (hp1_real.trans hpq_real)
  set θ : ℝ := (q₀ - p₀) / (p₀ * (q₀ - 1))
  have hθ_pos : 0 < θ := div_pos (sub_pos.2 hpq_real) (mul_pos hp_pos hq1_pos)
  have h1θ_eq : 1 - θ = q₀ * (p₀ - 1) / (p₀ * (q₀ - 1)) := by
    dsimp only [θ]; field_simp [hp_pos.ne', hq1_pos.ne']; ring
  have h1θ_pos : 0 < 1 - θ := by
    rw [h1θ_eq]
    exact div_pos (mul_pos hq_pos (sub_pos.2 hp1_real)) (mul_pos hp_pos hq1_pos)
  have hpθ_pos : 0 < p₀ * θ := mul_pos hp_pos hθ_pos
  have hpθ_lt_one : p₀ * θ < 1 := by
    have heq : p₀ * θ = (q₀ - p₀) / (q₀ - 1) := by
      dsimp only [θ]; field_simp [hp_pos.ne', hq1_pos.ne']
    rw [heq, div_lt_one hq1_pos]
    linarith
  set r₁ : ℝ := (p₀ * θ)⁻¹
  set r₂ : ℝ := (1 - p₀ * θ)⁻¹
  have hconj : Real.HolderConjugate r₁ r₂ :=
    Real.HolderConjugate.inv_one_sub_inv hpθ_pos hpθ_lt_one
  have hr₂_eq : r₂ = q₀ / (p₀ * (1 - θ)) := by
    have h1pθ : 1 - p₀ * θ = p₀ * (1 - θ) / q₀ := by
      rw [h1θ_eq]
      dsimp only [θ]
      field_simp [hp_pos.ne', hq_pos.ne', hq1_pos.ne']
      ring
    rw [show r₂ = (1 - p₀ * θ)⁻¹ from rfl, h1pθ, inv_div]
  let h : predualBall v → ℝ := fun φ ↦ ‖predualBallToFunction v φ x‖
  have hh_cont : Continuous h := by
    simpa only [h, canonicalContinuousMap_apply_apply] using
      ((canonicalContinuousMap v x).continuous).norm
  have hh_nn : ∀ φ, 0 ≤ h φ := fun _ ↦ _root_.norm_nonneg _
  let f₁ : predualBall v → ℝ := fun φ ↦ h φ ^ (p₀ * θ)
  let f₂ : predualBall v → ℝ := fun φ ↦ h φ ^ (p₀ * (1 - θ))
  have hf₁_cont : Continuous f₁ := hh_cont.rpow_const fun _ ↦ Or.inr hpθ_pos.le
  have hf₂_cont : Continuous f₂ :=
    hh_cont.rpow_const fun _ ↦ Or.inr (mul_pos hp_pos h1θ_pos).le
  obtain ⟨M₁, hM₁⟩ := isCompact_univ.exists_bound_of_continuousOn hf₁_cont.continuousOn
  have hf₁_mem : MemLp f₁ (ENNReal.ofReal r₁) ν :=
    MemLp.of_bound hf₁_cont.aestronglyMeasurable M₁
      (Filter.Eventually.of_forall fun φ ↦ hM₁ φ (Set.mem_univ φ))
  obtain ⟨M₂, hM₂⟩ := isCompact_univ.exists_bound_of_continuousOn hf₂_cont.continuousOn
  have hf₂_mem : MemLp f₂ (ENNReal.ofReal r₂) ν :=
    MemLp.of_bound hf₂_cont.aestronglyMeasurable M₂
      (Filter.Eventually.of_forall fun φ ↦ hM₂ φ (Set.mem_univ φ))
  have hhol := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (ae_of_all _ fun φ ↦ Real.rpow_nonneg (hh_nn φ) _)
    (ae_of_all _ fun φ ↦ Real.rpow_nonneg (hh_nn φ) _)
    hf₁_mem hf₂_mem
  have hprod : (fun φ ↦ f₁ φ * f₂ φ) = (fun φ ↦ h φ ^ p₀) := by
    funext φ
    dsimp only [f₁, f₂]
    rw [rpow_add_eq_mul_of_pos (hh_nn φ) hpθ_pos (mul_pos hp_pos h1θ_pos)]
    congr 1; ring
  have hleft_pow : (fun φ ↦ f₁ φ ^ r₁) = h := by
    funext φ
    dsimp only [f₁, r₁]
    rw [← Real.rpow_mul (hh_nn φ), mul_inv_cancel₀ hpθ_pos.ne', Real.rpow_one]
  have hright_pow : (fun φ ↦ f₂ φ ^ r₂) = (fun φ ↦ h φ ^ q₀) := by
    funext φ
    dsimp only [f₂]
    rw [hr₂_eq, ← Real.rpow_mul (hh_nn φ), mul_div_cancel₀ _ (mul_pos hp_pos h1θ_pos).ne']
  rw [hprod, hleft_pow, hright_pow] at hhol
  have hpow_p :
      (∫ φ : predualBall v, h φ ^ p₀ ∂ν) ^ (1 / p₀) ≤
        (∫ φ : predualBall v, h φ ∂ν) ^ θ *
          (∫ φ : predualBall v, h φ ^ q₀ ∂ν) ^ ((1 - θ) / q₀) := by
    have hnn₁ : 0 ≤ ∫ φ : predualBall v, h φ ∂ν := integral_nonneg fun φ ↦ hh_nn φ
    have hnn₂ : 0 ≤ ∫ φ : predualBall v, h φ ^ q₀ ∂ν :=
      integral_nonneg fun φ ↦ Real.rpow_nonneg (hh_nn φ) _
    calc (∫ φ : predualBall v, h φ ^ p₀ ∂ν) ^ (1 / p₀)
        ≤ ((∫ φ : predualBall v, h φ ∂ν) ^ (1 / r₁) *
            (∫ φ : predualBall v, h φ ^ q₀ ∂ν) ^ (1 / r₂)) ^ (1 / p₀) :=
          Real.rpow_le_rpow (integral_nonneg fun φ ↦ Real.rpow_nonneg (hh_nn φ) _) hhol
            (one_div_nonneg.2 hp_pos.le)
      _ = ((∫ φ : predualBall v, h φ ∂ν) ^ (1 / r₁)) ^ (1 / p₀) *
            ((∫ φ : predualBall v, h φ ^ q₀ ∂ν) ^ (1 / r₂)) ^ (1 / p₀) :=
          Real.mul_rpow (Real.rpow_nonneg hnn₁ _) (Real.rpow_nonneg hnn₂ _)
      _ = (∫ φ : predualBall v, h φ ∂ν) ^ θ *
            (∫ φ : predualBall v, h φ ^ q₀ ∂ν) ^ ((1 - θ) / q₀) := by
          rw [← Real.rpow_mul hnn₁, ← Real.rpow_mul hnn₂, hr₂_eq]
          have he1 : 1 / r₁ * (1 / p₀) = θ := by
            dsimp only [r₁]
            rw [one_div, inv_inv]
            field_simp [hp_pos.ne']
          have he2 : 1 / (q₀ / (p₀ * (1 - θ))) * (1 / p₀) = (1 - θ) / q₀ := by
            rw [one_div_div]; field_simp [hp_pos.ne', hq_pos.ne']
          rw [he1, he2]
  rw [norm_pietschLpMap_eq v hp_top ν x, norm_pietschLpMap_eq v ENNReal.one_ne_top ν x,
    norm_pietschLpMap_eq v hq ν x]
  have h1_eq : (∫ φ : predualBall v, h φ ^ (1 : ℝ≥0∞).toReal ∂ν) ^ (1 / (1 : ℝ≥0∞).toReal) =
      ∫ φ : predualBall v, h φ ∂ν := by
    simp
  have hq_rpow : ((∫ φ : predualBall v, h φ ^ q₀ ∂ν) ^ (1 / q₀)) ^ (1 - θ) =
      (∫ φ : predualBall v, h φ ^ q₀ ∂ν) ^ ((1 - θ) / q₀) := by
    rw [← Real.rpow_mul (integral_nonneg fun φ ↦ Real.rpow_nonneg (hh_nn φ) _),
      one_div_mul_eq_div]
  change (∫ φ : predualBall v, h φ ^ p₀ ∂ν) ^ (1 / p₀) ≤
      ((∫ φ : predualBall v, h φ ^ (1 : ℝ≥0∞).toReal ∂ν) ^ (1 / (1 : ℝ≥0∞).toReal)) ^ θ *
        ((∫ φ : predualBall v, h φ ^ q₀ ∂ν) ^ (1 / q₀)) ^ (1 - θ)
  rw [h1_eq, hq_rpow]
  exact hpow_p

private lemma series_extrapolation_bound {C θ M : ℝ} (hC : 0 ≤ C) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {a b : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n) (ha_le : ∀ n, a n ≤ M)
    (hb_nn : ∀ n, 0 ≤ b n) (hb_le : ∀ n, b n ≤ M)
    (hrec : ∀ n, a n ≤ C * b (n + 1) ^ θ * a (n + 1) ^ (1 - θ)) :
    a 0 ≤ 2 * (2 * C) ^ (1 / θ) * ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * b n := by
  let w : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 1)
  have hw_pos : ∀ n, 0 < w n := fun n ↦ pow_pos (by norm_num) _
  have hw_step : ∀ n, w n = 2 * w (n + 1) := fun n ↦ by
    dsimp only [w]; rw [pow_succ']; ring
  have hw_sum : Summable w :=
    (summable_geometric_two.comp_injective Nat.succ_injective).congr fun n ↦ by
      simp [w, one_div]
  have hM_nn : 0 ≤ M := (ha_nn 0).trans (ha_le 0)
  have ha_sum : Summable fun n ↦ w n * a n :=
    .of_nonneg_of_le (fun n ↦ mul_nonneg (hw_pos n).le (ha_nn n))
      (fun n ↦ mul_le_mul_of_nonneg_left (ha_le n) (hw_pos n).le) (hw_sum.mul_right M)
  have hb_sum : Summable fun n ↦ w n * b n :=
    .of_nonneg_of_le (fun n ↦ mul_nonneg (hw_pos n).le (hb_nn n))
      (fun n ↦ mul_le_mul_of_nonneg_left (hb_le n) (hw_pos n).le) (hw_sum.mul_right M)
  let A : ℝ := ∑' n : ℕ, w n * a n
  let B : ℝ := ∑' n : ℕ, w n * b n
  have hA_nn : 0 ≤ A := tsum_nonneg fun n ↦ mul_nonneg (hw_pos n).le (ha_nn n)
  have hB_nn : 0 ≤ B := tsum_nonneg fun n ↦ mul_nonneg (hw_pos n).le (hb_nn n)
  have ha_shift_sum : Summable fun n ↦ w n * a (n + 1) := by
    have hshift : Summable fun n ↦ w (n + 1) * a (n + 1) :=
      ha_sum.comp_injective Nat.succ_injective
    exact (hshift.mul_left 2).congr fun n ↦ by rw [hw_step n]; ring
  have hb_shift_sum : Summable fun n ↦ w n * b (n + 1) := by
    have hshift : Summable fun n ↦ w (n + 1) * b (n + 1) :=
      hb_sum.comp_injective Nat.succ_injective
    exact (hshift.mul_left 2).congr fun n ↦ by rw [hw_step n]; ring
  have hA_shift_le : ∑' n : ℕ, w n * a (n + 1) ≤ 2 * A := by
    have heq : (∑' n : ℕ, w n * a (n + 1)) = 2 * ∑' n : ℕ, w (n + 1) * a (n + 1) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      rw [hw_step n]; ring
    rw [heq]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    have hsplit := ha_sum.tsum_eq_zero_add
    linarith [mul_nonneg (hw_pos 0).le (ha_nn 0)]
  have hB_shift_le : ∑' n : ℕ, w n * b (n + 1) ≤ 2 * B := by
    have heq : (∑' n : ℕ, w n * b (n + 1)) = 2 * ∑' n : ℕ, w (n + 1) * b (n + 1) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      rw [hw_step n]; ring
    rw [heq]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    have hsplit := hb_sum.tsum_eq_zero_add
    linarith [mul_nonneg (hw_pos 0).le (hb_nn 0)]
  have hconj : Real.HolderConjugate θ⁻¹ (1 - θ)⁻¹ :=
    Real.HolderConjugate.inv_one_sub_inv hθ0 hθ1
  let u : ℕ → ℝ := fun n ↦ (w n * b (n + 1)) ^ θ
  let vseq : ℕ → ℝ := fun n ↦ (w n * a (n + 1)) ^ (1 - θ)
  have hu_sum : Summable fun n ↦ u n ^ θ⁻¹ := by
    refine hb_shift_sum.congr fun n ↦ ?_
    dsimp only [u]
    rw [← Real.rpow_mul (mul_nonneg (hw_pos n).le (hb_nn (n + 1))),
      mul_inv_cancel₀ hθ0.ne', Real.rpow_one]
  have hv_sum : Summable fun n ↦ vseq n ^ (1 - θ)⁻¹ := by
    refine ha_shift_sum.congr fun n ↦ ?_
    dsimp only [vseq]
    rw [← Real.rpow_mul (mul_nonneg (hw_pos n).le (ha_nn (n + 1))),
      mul_inv_cancel₀ (sub_pos.2 hθ1).ne', Real.rpow_one]
  have hhol := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg hconj
    (fun n ↦ Real.rpow_nonneg (mul_nonneg (hw_pos n).le (hb_nn (n + 1))) _)
    (fun n ↦ Real.rpow_nonneg (mul_nonneg (hw_pos n).le (ha_nn (n + 1))) _)
    hu_sum hv_sum
  have hrec_w : ∀ n, w n * a n ≤ C * (u n * vseq n) := by
    intro n
    have h1 : u n * vseq n = w n * (b (n + 1) ^ θ * a (n + 1) ^ (1 - θ)) := by
      dsimp only [u, vseq]
      rw [Real.mul_rpow (hw_pos n).le (hb_nn (n + 1)),
        Real.mul_rpow (hw_pos n).le (ha_nn (n + 1))]
      have hw_pow : w n ^ θ * w n ^ (1 - θ) = w n := by
        rw [rpow_add_eq_mul_of_pos (hw_pos n).le hθ0 (sub_pos.2 hθ1), add_sub_cancel,
          Real.rpow_one]
      calc (w n ^ θ * b (n + 1) ^ θ) * (w n ^ (1 - θ) * a (n + 1) ^ (1 - θ))
          = (w n ^ θ * w n ^ (1 - θ)) * (b (n + 1) ^ θ * a (n + 1) ^ (1 - θ)) := by ring
        _ = w n * (b (n + 1) ^ θ * a (n + 1) ^ (1 - θ)) := by rw [hw_pow]
    rw [h1]
    calc w n * a n ≤ w n * (C * b (n + 1) ^ θ * a (n + 1) ^ (1 - θ)) :=
          mul_le_mul_of_nonneg_left (hrec n) (hw_pos n).le
      _ = C * (w n * (b (n + 1) ^ θ * a (n + 1) ^ (1 - θ))) := by ring
  have hA_le : A ≤ C * (2 * B) ^ θ * (2 * A) ^ (1 - θ) := by
    calc A = ∑' n : ℕ, w n * a n := rfl
      _ ≤ ∑' n : ℕ, C * (u n * vseq n) :=
          ha_sum.tsum_le_tsum hrec_w (hhol.1.mul_left C)
      _ = C * ∑' n : ℕ, u n * vseq n := tsum_mul_left
      _ ≤ C * ((∑' n : ℕ, u n ^ θ⁻¹) ^ (1 / θ⁻¹) *
            (∑' n : ℕ, vseq n ^ (1 - θ)⁻¹) ^ (1 / (1 - θ)⁻¹)) :=
          mul_le_mul_of_nonneg_left hhol.2 hC
      _ = C * ((∑' n : ℕ, w n * b (n + 1)) ^ θ *
            (∑' n : ℕ, w n * a (n + 1)) ^ (1 - θ)) := by
          congr 2
          · rw [one_div, inv_inv]
            congr 1
            refine tsum_congr fun n ↦ ?_
            dsimp only [u]
            rw [← Real.rpow_mul (mul_nonneg (hw_pos n).le (hb_nn (n + 1))),
              mul_inv_cancel₀ hθ0.ne', Real.rpow_one]
          · rw [one_div, inv_inv]
            congr 1
            refine tsum_congr fun n ↦ ?_
            dsimp only [vseq]
            rw [← Real.rpow_mul (mul_nonneg (hw_pos n).le (ha_nn (n + 1))),
              mul_inv_cancel₀ (sub_pos.2 hθ1).ne', Real.rpow_one]
      _ ≤ C * ((2 * B) ^ θ * (2 * A) ^ (1 - θ)) := by
          refine mul_le_mul_of_nonneg_left ?_ hC
          refine mul_le_mul
            (Real.rpow_le_rpow
              (tsum_nonneg fun n ↦ mul_nonneg (hw_pos n).le (hb_nn (n + 1)))
              hB_shift_le hθ0.le)
            (Real.rpow_le_rpow
              (tsum_nonneg fun n ↦ mul_nonneg (hw_pos n).le (ha_nn (n + 1)))
              hA_shift_le (sub_pos.2 hθ1).le)
            (Real.rpow_nonneg
              (tsum_nonneg fun n ↦ mul_nonneg (hw_pos n).le (ha_nn (n + 1))) _)
            (Real.rpow_nonneg (mul_nonneg zero_le_two hB_nn) _)
      _ = C * (2 * B) ^ θ * (2 * A) ^ (1 - θ) := by ring
  have hA_bound : A ≤ (2 * C) ^ (1 / θ) * B := by
    rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
    · rw [← hA0]
      exact mul_nonneg (Real.rpow_nonneg (mul_nonneg zero_le_two hC) _) hB_nn
    · have hA1θ_pos : 0 < A ^ (1 - θ) := Real.rpow_pos_of_pos hA_pos _
      have hA_θ_le : A ^ θ * A ^ (1 - θ) ≤ (2 * C * B ^ θ) * A ^ (1 - θ) := by
        have h1 : A ^ θ * A ^ (1 - θ) = A := by
          rw [rpow_add_eq_mul_of_pos hA_nn hθ0 (sub_pos.2 hθ1), add_sub_cancel, Real.rpow_one]
        have h2 : C * (2 * B) ^ θ * (2 * A) ^ (1 - θ) = (2 * C * B ^ θ) * A ^ (1 - θ) := by
          rw [Real.mul_rpow zero_le_two hB_nn, Real.mul_rpow zero_le_two hA_nn]
          have h2_pow : (2 : ℝ) ^ θ * (2 : ℝ) ^ (1 - θ) = 2 := by
            rw [rpow_add_eq_mul_of_pos zero_le_two hθ0 (sub_pos.2 hθ1), add_sub_cancel,
              Real.rpow_one]
          calc C * ((2 : ℝ) ^ θ * B ^ θ) * ((2 : ℝ) ^ (1 - θ) * A ^ (1 - θ))
              = ((2 : ℝ) ^ θ * (2 : ℝ) ^ (1 - θ)) * C * B ^ θ * A ^ (1 - θ) := by ring
            _ = (2 * C * B ^ θ) * A ^ (1 - θ) := by rw [h2_pow]
        exact h1.symm ▸ h2 ▸ hA_le
      have hA_θ : A ^ θ ≤ 2 * C * B ^ θ := le_of_mul_le_mul_right hA_θ_le hA1θ_pos
      calc A = (A ^ θ) ^ (1 / θ) := by
            rw [← Real.rpow_mul hA_nn, mul_one_div_cancel hθ0.ne', Real.rpow_one]
        _ ≤ (2 * C * B ^ θ) ^ (1 / θ) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hA_nn _) hA_θ (one_div_nonneg.2 hθ0.le)
        _ = (2 * C) ^ (1 / θ) * (B ^ θ) ^ (1 / θ) :=
            Real.mul_rpow (mul_nonneg zero_le_two hC) (Real.rpow_nonneg hB_nn _)
        _ = (2 * C) ^ (1 / θ) * B := by
            rw [← Real.rpow_mul hB_nn, mul_one_div_cancel hθ0.ne', Real.rpow_one]
  have ha0_le : a 0 ≤ 2 * A := by
    have h0 : w 0 * a 0 ≤ A := by
      have hsplit := ha_sum.tsum_eq_zero_add
      have htail : 0 ≤ ∑' n : ℕ, w (n + 1) * a (n + 1) :=
        tsum_nonneg fun n ↦ mul_nonneg (hw_pos (n + 1)).le (ha_nn (n + 1))
      linarith
    have hw0 : w 0 = 1 / 2 := by simp [w]
    rw [hw0] at h0
    linarith
  calc a 0 ≤ 2 * A := ha0_le
    _ ≤ 2 * ((2 * C) ^ (1 / θ) * B) := mul_le_mul_of_nonneg_left hA_bound zero_le_two
    _ = 2 * (2 * C) ^ (1 / θ) * B := by ring

/-- Quantitative **Maurey extrapolation theorem** for $p$-summing weighted holomorphic
mappings: if $1 < p < q < \infty$ and $\Pi_q^{\mathcal{H}_v}(U, \ell_q) =
\Pi_p^{\mathcal{H}_v}(U, \ell_q)$, then there exists a constant $c \ge 0$ (independent of $F$
and $f$) such that every $f \in \Pi_q^{\mathcal{H}_v}(U, F)$ is $1$-summing weighted holomorphic
with $\pi_1^{\mathcal{H}_v}(f) \le c \pi_q^{\mathcal{H}_v}(f)$. -/
theorem maurey_extrapolation_norm_le {U : Opens E} {v : HolomorphicWeight U}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hpq : p < q) (hq : q ≠ ∞)
    (hcoin : ∀ h : WeightedHolomorphic v (lp (fun _ : ℕ ↦ ℂ) q),
      IsWeightedHolomorphicSumming q h ↔ IsWeightedHolomorphicSumming p h) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
        (f : WeightedHolomorphic v F),
        IsWeightedHolomorphicSumming q f →
          IsWeightedHolomorphicSumming 1 f ∧
            weightedHolomorphicSummingNorm 1 f ≤ c * weightedHolomorphicSummingNorm q f := by
  let ℓq := lp (fun _ : ℕ ↦ ℂ) q
  let inc : WeightedHolomorphicSumming v ℓq p →L[ℂ] WeightedHolomorphicSumming v ℓq q :=
    weightedHolomorphicSumming_inclusion v ℓq hpq.le
  have hinj : LinearMap.ker inc.toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro f₁ f₂ hf
    exact WeightedHolomorphicSumming.ext
      (congrArg (fun g : WeightedHolomorphicSumming v ℓq q ↦ g.toWeightedHolomorphic) hf)
  have hsurj : LinearMap.range inc.toLinearMap = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro g
    exact ⟨⟨g.toWeightedHolomorphic, (hcoin g.toWeightedHolomorphic).1 g.isSumming⟩,
      WeightedHolomorphicSumming.ext rfl⟩
  let equiv : WeightedHolomorphicSumming v ℓq p ≃L[ℂ] WeightedHolomorphicSumming v ℓq q :=
    ContinuousLinearEquiv.ofBijective inc hinj hsurj
  let C : ℝ := ‖equiv.symm.toContinuousLinearMap‖
  have hC0 : 0 ≤ C := _root_.norm_nonneg _
  have hstep : ∀ h : WeightedHolomorphic v ℓq, IsWeightedHolomorphicSumming q h →
      IsWeightedHolomorphicSumming p h ∧
        weightedHolomorphicSummingNorm p h ≤ C * weightedHolomorphicSummingNorm q h := by
    intro h hhq
    let hq_elem : WeightedHolomorphicSumming v ℓq q := ⟨h, hhq⟩
    let hp_elem : WeightedHolomorphicSumming v ℓq p := equiv.symm hq_elem
    have hpeq : hp_elem.toWeightedHolomorphic = h := by
      have h1 : inc hp_elem = hq_elem := equiv.apply_symm_apply hq_elem
      exact congrArg
        (fun g : WeightedHolomorphicSumming v ℓq q ↦ g.toWeightedHolomorphic) h1
    refine ⟨hpeq ▸ hp_elem.isSumming, ?_⟩
    have hnorm_p : weightedHolomorphicSummingNorm p h = ‖hp_elem‖ := by
      rw [WeightedHolomorphicSumming.norm_def, hpeq]
    rw [hnorm_p]
    exact equiv.symm.toContinuousLinearMap.le_opNorm hq_elem
  have hp_top : p ≠ ∞ := (hpq.trans_le le_top).ne
  have hp1_real : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hpq_real : p.toReal < q.toReal := ENNReal.toReal_strict_mono hq hpq
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp1_real
  have hq1_pos : 0 < q.toReal - 1 := by linarith
  let θ : ℝ := (q.toReal - p.toReal) / (p.toReal * (q.toReal - 1))
  have hθ0 : 0 < θ := div_pos (sub_pos.2 hpq_real) (mul_pos hp_pos hq1_pos)
  have hθ1 : θ < 1 := by
    have heq : 1 - θ = q.toReal * (p.toReal - 1) / (p.toReal * (q.toReal - 1)) := by
      dsimp only [θ]; field_simp [hp_pos.ne', hq1_pos.ne']; ring
    have hpos : 0 < 1 - θ := by
      rw [heq]
      exact div_pos (mul_pos (hp_pos.trans hpq_real) (sub_pos.2 hp1_real))
        (mul_pos hp_pos hq1_pos)
    linarith
  let c : ℝ := 2 * (2 * C) ^ (1 / θ)
  have hc0 : 0 ≤ c := mul_nonneg zero_le_two (Real.rpow_nonneg (mul_nonneg zero_le_two hC0) _)
  refine ⟨c, hc0, fun {F} _ _ _ f hfq ↦ ?_⟩
  obtain ⟨μ₀, hμ₀_prob, _, hμ₀_dom⟩ := exists_pietsch_measure hq hfq
  let nextProb : {μ : Measure (predualBall v) // IsProbabilityMeasure μ} →
      {μ : Measure (predualBall v) // IsProbabilityMeasure μ} := fun μ ↦
    have : IsProbabilityMeasure μ.1 := μ.2
    have hpm := pietschLpMap_summing_of_coin v hp1 hpq hq hC0 hstep μ.1
    have hex := exists_pietsch_measure_of_norm_le hp_top hC0 hpm.1 hpm.2
    ⟨hex.choose, hex.choose_spec.1⟩
  have hnext_dom : ∀ (μ : {μ : Measure (predualBall v) // IsProbabilityMeasure μ}) (x : U),
      (∫ φ : predualBall v, ‖predualBallToFunction v φ x‖ ^ q.toReal ∂μ.1) ^ (1 / q.toReal) ≤
        C * (∫ φ : predualBall v,
          ‖predualBallToFunction v φ x‖ ^ p.toReal ∂(nextProb μ).1) ^ (1 / p.toReal) := by
    intro μ x
    have : IsProbabilityMeasure μ.1 := μ.2
    have hpm := pietschLpMap_summing_of_coin v hp1 hpq hq hC0 hstep μ.1
    have hex := exists_pietsch_measure_of_norm_le hp_top hC0 hpm.1 hpm.2
    calc (∫ φ : predualBall v, ‖predualBallToFunction v φ x‖ ^ q.toReal ∂μ.1) ^ (1 / q.toReal)
        = ‖pietschLpMap v q μ.1 x‖ := (norm_pietschLpMap_eq v hq μ.1 x).symm
      _ ≤ C * (∫ φ : predualBall v,
            ‖predualBallToFunction v φ x‖ ^ p.toReal ∂(nextProb μ).1) ^ (1 / p.toReal) :=
          hex.choose_spec.2.2 x
  let μSeq : ℕ → {μ : Measure (predualBall v) // IsProbabilityMeasure μ} :=
    fun n ↦ Nat.iterate nextProb n ⟨μ₀, hμ₀_prob⟩
  have hμSeq_step : ∀ (n : ℕ) (x : U),
      (∫ φ : predualBall v,
          ‖predualBallToFunction v φ x‖ ^ q.toReal ∂(μSeq n).1) ^ (1 / q.toReal) ≤
        C * (∫ φ : predualBall v,
          ‖predualBallToFunction v φ x‖ ^ p.toReal ∂(μSeq (n + 1)).1) ^ (1 / p.toReal) := by
    intro n x
    have h1 := hnext_dom (μSeq n) x
    dsimp only [μSeq] at h1 ⊢
    rwa [Function.iterate_succ_apply']
  let muSum : Measure (predualBall v) :=
    Measure.sum fun n : ℕ ↦ ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ • (μSeq n).1
  have hmuSum_prob : IsProbabilityMeasure muSum := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have hterm : ∀ n : ℕ, (((2 : ℝ≥0∞) ^ (n + 1))⁻¹ • (μSeq n).1) Set.univ =
        ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) := by
      intro n
      have : IsProbabilityMeasure (μSeq n).1 := (μSeq n).2
      rw [smul_apply, smul_eq_mul, measure_univ, mul_one, ENNReal.inv_pow]
    simp_rw [hterm]
    have hgeom : (∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (n + 1)) =
        (2 : ℝ≥0∞)⁻¹ * ∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ n := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      rw [pow_succ']
    rw [hgeom, ENNReal.tsum_geometric]
    have htwo : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
      rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),
        ENNReal.toReal_sub_of_le (by norm_num) (by simp), ENNReal.toReal_one, ENNReal.toReal_inv,
        ENNReal.toReal_ofNat]
      norm_num
    rw [htwo, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  have hdom_muSum : ∀ x : U, ‖f x‖ ≤
      (c * weightedHolomorphicSummingNorm q f) *
        (∫ φ : predualBall v, ‖predualBallToFunction v φ x‖ ^ (1 : ℝ≥0∞).toReal ∂muSum) ^
          (1 / (1 : ℝ≥0∞).toReal) := by
    intro x
    let a : ℕ → ℝ := fun n ↦
      (∫ φ : predualBall v,
        ‖predualBallToFunction v φ x‖ ^ q.toReal ∂(μSeq n).1) ^ (1 / q.toReal)
    let b : ℕ → ℝ := fun n ↦
      ∫ φ : predualBall v, ‖predualBallToFunction v φ x‖ ∂(μSeq n).1
    have ha_nn : ∀ n, 0 ≤ a n := fun n ↦
      Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) _) _
    have hb_nn : ∀ n, 0 ≤ b n := fun n ↦ integral_nonneg fun _ ↦ _root_.norm_nonneg _
    have ha_le : ∀ n, a n ≤ (v x)⁻¹ := fun n ↦ by
      have : IsProbabilityMeasure (μSeq n).1 := (μSeq n).2
      calc a n = ‖pietschLpMap v q (μSeq n).1 x‖ := (norm_pietschLpMap_eq v hq (μSeq n).1 x).symm
        _ ≤ (v x)⁻¹ := norm_pietschLpMap_le_inv v hq (μSeq n).1 x
    have hb_le : ∀ n, b n ≤ (v x)⁻¹ := fun n ↦ by
      have : IsProbabilityMeasure (μSeq n).1 := (μSeq n).2
      have h1 : ‖pietschLpMap v 1 (μSeq n).1 x‖ = b n := by
        rw [norm_pietschLpMap_eq v ENNReal.one_ne_top (μSeq n).1 x]
        simp [b]
      rw [← h1]
      exact norm_pietschLpMap_le_inv v ENNReal.one_ne_top (μSeq n).1 x
    have hrec : ∀ n, a n ≤ C * b (n + 1) ^ θ * a (n + 1) ^ (1 - θ) := by
      intro n
      have : IsProbabilityMeasure (μSeq (n + 1)).1 := (μSeq (n + 1)).2
      have hlit := littlewood_integral_le v hp1 hpq hq (μSeq (n + 1)).1 x
      rw [norm_pietschLpMap_eq v hp_top (μSeq (n + 1)).1 x,
        norm_pietschLpMap_eq v ENNReal.one_ne_top (μSeq (n + 1)).1 x,
        norm_pietschLpMap_eq v hq (μSeq (n + 1)).1 x] at hlit
      have h1_simp :
          (∫ φ : predualBall v,
            ‖predualBallToFunction v φ x‖ ^ (1 : ℝ≥0∞).toReal ∂(μSeq (n + 1)).1) ^
            (1 / (1 : ℝ≥0∞).toReal) = b (n + 1) := by
        simp [b]
      rw [h1_simp] at hlit
      calc a n ≤ C * (∫ φ : predualBall v,
              ‖predualBallToFunction v φ x‖ ^ p.toReal ∂(μSeq (n + 1)).1) ^ (1 / p.toReal) :=
            hμSeq_step n x
        _ ≤ C * (b (n + 1) ^ θ * a (n + 1) ^ (1 - θ)) :=
            mul_le_mul_of_nonneg_left hlit hC0
        _ = C * b (n + 1) ^ θ * a (n + 1) ^ (1 - θ) := by ring
    have ha0_le := series_extrapolation_bound hC0 hθ0 hθ1 ha_nn ha_le hb_nn hb_le hrec
    have hmem_int : Integrable (fun φ : predualBall v ↦ ‖predualBallToFunction v φ x‖) muSum := by
      have hmem := ContinuousMap.memLp (p := 1) muSum ℂ (canonicalContinuousMap v x)
      simpa only [canonicalContinuousMap_apply_apply] using hmem.norm.integrable le_rfl
    have htsum_eq :
        ∫ φ : predualBall v, ‖predualBallToFunction v φ x‖ ∂muSum =
          ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * b n := by
      rw [integral_sum_measure hmem_int]
      refine tsum_congr fun n ↦ ?_
      have : IsProbabilityMeasure (μSeq n).1 := (μSeq n).2
      rw [integral_smul_measure, smul_eq_mul]
      have hw_real : (((2 : ℝ≥0∞) ^ (n + 1))⁻¹).toReal = (1 / 2 : ℝ) ^ (n + 1) := by
        rw [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, one_div, inv_pow]
      rw [hw_real]
    have hfx_a0 : ‖f x‖ ≤ weightedHolomorphicSummingNorm q f * a 0 := by
      have ha0 : a 0 = (∫ φ : predualBall v,
          ‖predualBallToFunction v φ x‖ ^ q.toReal ∂μ₀) ^ (1 / q.toReal) := rfl
      rw [ha0]
      exact hμ₀_dom x
    have hI_eq :
        (∫ φ : predualBall v, ‖predualBallToFunction v φ x‖ ^ (1 : ℝ≥0∞).toReal ∂muSum) ^
          (1 / (1 : ℝ≥0∞).toReal) =
          ∫ φ : predualBall v, ‖predualBallToFunction v φ x‖ ∂muSum := by
      simp
    rw [hI_eq, htsum_eq]
    calc ‖f x‖ ≤ weightedHolomorphicSummingNorm q f * a 0 := hfx_a0
      _ ≤ weightedHolomorphicSummingNorm q f *
            (c * ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * b n) :=
          mul_le_mul_of_nonneg_left ha0_le (weightedHolomorphicSummingNorm_nonneg q f)
      _ = (c * weightedHolomorphicSummingNorm q f) *
            ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * b n := by ring
  exact pietsch_domination_of_measure ENNReal.one_ne_top
    (mul_nonneg hc0 (weightedHolomorphicSummingNorm_nonneg q f)) muSum hdom_muSum

/-- **Maurey extrapolation theorem** for $p$-summing weighted holomorphic mappings: if
$1 < p < q < \infty$ and $\Pi_q^{\mathcal{H}_v}(U, \ell_q) = \Pi_p^{\mathcal{H}_v}(U, \ell_q)$,
then $\Pi_q^{\mathcal{H}_v}(U, F) = \Pi_1^{\mathcal{H}_v}(U, F)$ for every complex Banach space
$F$. -/
theorem maurey_extrapolation {U : Opens E} {v : HolomorphicWeight U}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hpq : p < q) (hq : q ≠ ∞)
    (hcoin : ∀ h : WeightedHolomorphic v (lp (fun _ : ℕ ↦ ℂ) q),
      IsWeightedHolomorphicSumming q h ↔ IsWeightedHolomorphicSumming p h)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f : WeightedHolomorphic v F) :
    IsWeightedHolomorphicSumming q f ↔ IsWeightedHolomorphicSumming 1 f := by
  refine ⟨fun hfq ↦ ?_, fun hf1 ↦ (isWeightedHolomorphicSumming_of_le Fact.out hf1).1⟩
  obtain ⟨_, _, hc⟩ := maurey_extrapolation_norm_le hp1 hpq hq hcoin
  exact (hc f hfq).1

/-- One-sided variant of Maurey's extrapolation theorem, requiring only the inclusion
$\Pi_q^{\mathcal{H}_v}(U, \ell_q) \subseteq \Pi_p^{\mathcal{H}_v}(U, \ell_q)$ (since the
converse inclusion holds unconditionally by monotonicity in the exponent). -/
theorem maurey_extrapolation_of_subset {U : Opens E} {v : HolomorphicWeight U}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hpq : p < q) (hq : q ≠ ∞)
    (hsub : ∀ h : WeightedHolomorphic v (lp (fun _ : ℕ ↦ ℂ) q),
      IsWeightedHolomorphicSumming q h → IsWeightedHolomorphicSumming p h)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f : WeightedHolomorphic v F) :
    IsWeightedHolomorphicSumming q f ↔ IsWeightedHolomorphicSumming 1 f :=
  maurey_extrapolation hp1 hpq hq
    (fun h ↦ ⟨hsub h, fun hhp ↦ (isWeightedHolomorphicSumming_of_le hpq.le hhp).1⟩) f

end MaureyExtrapolation

end Papers.arxiv_2501_15863

end
