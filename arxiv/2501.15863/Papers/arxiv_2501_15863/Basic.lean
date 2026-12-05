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

public import PaperLib.Analysis.BanachIdeal.WeightedHolomorphic
public import TauCeti.Analysis.Normed.Operator.AbsolutelySumming.Basic

import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# $p$-Summing Weighted Holomorphic Mappings and Injective Banach Ideal Property

Banach-valued $p$-summing weighted holomorphic mappings $\Pi_p^{\mathcal{H}_v}(U, F)$ for
$1 \le p \le \infty$, their relation to $p$-summing linearizations, and the injective Banach
weighted holomorphic ideal structure on $[\Pi_p^{\mathcal{H}_v}, \pi_p^{\mathcal{H}_v}]$.

## Main declarations

* `Papers.«arxiv-2501.15863».IsWeightedHolomorphicSumming` and
  `Papers.«arxiv-2501.15863».weightedHolomorphicSummingNorm`: $p$-summing weighted holomorphic
  mappings $\Pi_p^{\mathcal{H}_v}(U, F)$ and the norm $\pi_p^{\mathcal{H}_v}$ for
  $1 \le p \le \infty$.
* `Papers.«arxiv-2501.15863».WeightedHolomorphicSumming`: bundled Banach space
  $(\Pi_p^{\mathcal{H}_v}(U, F), \pi_p^{\mathcal{H}_v})$.
* `Papers.«arxiv-2501.15863».norm_le_weightedHolomorphicSummingNorm`,
  `Papers.«arxiv-2501.15863».isWeightedHolomorphicSumming_top`,
  `Papers.«arxiv-2501.15863».weightedHolomorphicSummingNorm_top`,
  `Papers.«arxiv-2501.15863».isWeightedHolomorphicSumming_of_bounded_weight`,
  `Papers.«arxiv-2501.15863».weightedHolomorphic_of_summing_bound`: weighted norm domination,
  coincidence at $p = \infty$, and bounded-weight criterion.
* `Papers.«arxiv-2501.15863».isWeightedHolomorphicSumming_of_linearization`,
  `Papers.«arxiv-2501.15863».weightedHolomorphicSummingNorm_le_linearization`: transfer from
  $p$-summing linearizations $T_f$.
* `Papers.«arxiv-2501.15863».isWeightedHolomorphicSumming_postcomp_of_summing`,
  `Papers.«arxiv-2501.15863».weightedHolomorphicSummingNorm_postcomp_le`: postcomposition with
  $p$-summing linear operators.
* `Papers.«arxiv-2501.15863».weightedHolomorphicSummingNorm_smulLeft`,
  `Papers.«arxiv-2501.15863».isWeightedHolomorphicSumming_ideal`,
  `Papers.«arxiv-2501.15863».weightedHolomorphicSummingNorm_ideal_le`,
  `Papers.«arxiv-2501.15863».isWeightedHolomorphicSumming_ideal_subset`,
  `Papers.«arxiv-2501.15863».isWeightedHolomorphicSumming_of_isometry_comp`,
  `Papers.«arxiv-2501.15863».weightedHolomorphicSummingNorm_of_isometry_comp`: injective Banach
  weighted holomorphic ideal properties.

## Source correspondence

Formalizes Section 1 (`arXiv:2501.15863v5`,
`On-p-summability__v2,_March_24_2026_.tex`):
* Definition 1.1 (`def-p-summing weighted holomorphic`).
* Remark 1 (`rem-p-summing weighted holomorphic`).
* Theorem 1.3 (`t1.2`) and Corollary 1.4 (`new corollary`).
* Proposition 1.5 (`ideal summing`).
-/

public section

noncomputable section

open BoundedContinuousFunction Filter Metric Set TopologicalSpace Topology
open scoped ENNReal
open WeightedHolomorphicFunctions

namespace Papers.arxiv_2501_15863

section SummingDefinition

variable {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The weak $p$-norm quantity
$\sup_{g \in B_{\mathcal{H}_v(U)}} \|(\lambda_i v(x_i) g(x_i))_{i=1}^n\|_{\ell_p^n}$
used in the $p$-summing weighted holomorphic condition. -/
def weightedWeakSup {U : Opens E} (v : HolomorphicWeight U) (p : ℝ≥0∞)
    {n : ℕ} (lam : Fin n → ℂ) (x : Fin n → U) : ℝ :=
  ⨆ g : Metric.closedBall (0 : WeightedHolomorphic v ℂ) 1,
    ‖WithLp.toLp p (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • g.1 (x i))‖

/-- The weighted point-evaluation family
$i \mapsto \lambda_i v(x_i) \Delta_v(x_i) \in \mathcal{G}_v(U)$. -/
def canonicalWeightedFamily {U : Opens E} (v : HolomorphicWeight U)
    {n : ℕ} (lam : Fin n → ℂ) (x : Fin n → U) : Fin n → geometricPredual v :=
  fun i ↦ (lam i * (v (x i) : ℂ)) • canonicalMap v (x i)

/-- Identification of `weightedWeakSup` with `TauCeti.weakLpNorm` of `canonicalWeightedFamily`
via the isometric isomorphism $J_v : \mathcal{H}_v(U) \simeq_{\mathrm{li}} \mathcal{G}_v(U)^*$. -/
theorem weightedWeakSup_eq_weakLpNorm {U : Opens E} (v : HolomorphicWeight U) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {n : ℕ} (lam : Fin n → ℂ) (x : Fin n → U) :
    weightedWeakSup v p lam x =
      TauCeti.weakLpNorm (𝕜 := ℂ) p (canonicalWeightedFamily v lam x) := by
  have hnonempty : Nonempty (Metric.closedBall (0 : WeightedHolomorphic v ℂ) 1) :=
    ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  have hbdd : BddAbove (Set.range fun g : Metric.closedBall (0 : WeightedHolomorphic v ℂ) 1 ↦
      ‖WithLp.toLp p (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • g.1 (x i))‖) := by
    refine ⟨TauCeti.weakLpNorm (𝕜 := ℂ) p (canonicalWeightedFamily v lam x), ?_⟩
    rintro _ ⟨g, rfl⟩
    have hφ : ‖predualDualEquiv v g.1‖ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map]
      exact mem_closedBall_zero_iff.1 g.2
    have hev : (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • g.1 (x i)) =
        (fun i : Fin n ↦ predualDualEquiv v g.1 (canonicalWeightedFamily v lam x i)) := by
      funext i
      simp [canonicalWeightedFamily, predualDualEquiv_apply, canonicalMap_apply_coe,
        evalFunctional_apply, smul_eq_mul]
    simp only [hev]
    calc ‖WithLp.toLp p (fun i ↦ predualDualEquiv v g.1 (canonicalWeightedFamily v lam x i))‖
        ≤ TauCeti.weakLpNorm (𝕜 := ℂ) p (canonicalWeightedFamily v lam x) *
            ‖predualDualEquiv v g.1‖ :=
          TauCeti.norm_eval_le_weakLpNorm p
            (canonicalWeightedFamily v lam x) (predualDualEquiv v g.1)
      _ ≤ TauCeti.weakLpNorm (𝕜 := ℂ) p (canonicalWeightedFamily v lam x) * 1 :=
          mul_le_mul_of_nonneg_left hφ (apply_nonneg (TauCeti.weakLpNorm (𝕜 := ℂ) p) _)
      _ = TauCeti.weakLpNorm (𝕜 := ℂ) p (canonicalWeightedFamily v lam x) := mul_one _
  refine le_antisymm (ciSup_le fun g ↦ ?_) ?_
  · have hφ : ‖predualDualEquiv v g.1‖ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map]
      exact mem_closedBall_zero_iff.1 g.2
    have hev : (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • g.1 (x i)) =
        (fun i : Fin n ↦ predualDualEquiv v g.1 (canonicalWeightedFamily v lam x i)) := by
      funext i
      simp [canonicalWeightedFamily, predualDualEquiv_apply, canonicalMap_apply_coe,
        evalFunctional_apply, smul_eq_mul]
    simp only [hev]
    calc ‖WithLp.toLp p (fun i ↦ predualDualEquiv v g.1 (canonicalWeightedFamily v lam x i))‖
        ≤ TauCeti.weakLpNorm (𝕜 := ℂ) p (canonicalWeightedFamily v lam x) *
            ‖predualDualEquiv v g.1‖ :=
          TauCeti.norm_eval_le_weakLpNorm p
            (canonicalWeightedFamily v lam x) (predualDualEquiv v g.1)
      _ ≤ TauCeti.weakLpNorm (𝕜 := ℂ) p (canonicalWeightedFamily v lam x) * 1 :=
          mul_le_mul_of_nonneg_left hφ (apply_nonneg (TauCeti.weakLpNorm (𝕜 := ℂ) p) _)
      _ = TauCeti.weakLpNorm (𝕜 := ℂ) p (canonicalWeightedFamily v lam x) := mul_one _
  · rw [TauCeti.weakLpNorm_le_iff_unitBall]
    intro φ hφ
    let g : WeightedHolomorphic v ℂ := (predualDualEquiv v).symm φ
    have hg : g ∈ Metric.closedBall (0 : WeightedHolomorphic v ℂ) 1 := by
      rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
      exact hφ
    have hev : (fun i : Fin n ↦ φ (canonicalWeightedFamily v lam x i)) =
        (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • g (x i)) := by
      funext i
      simp [g, canonicalWeightedFamily, smul_eq_mul]
    rw [hev]
    exact le_ciSup hbdd ⟨g, hg⟩

theorem weightedWeakSup_nonneg {U : Opens E} (v : HolomorphicWeight U) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {n : ℕ} (lam : Fin n → ℂ) (x : Fin n → U) : 0 ≤ weightedWeakSup v p lam x := by
  rw [weightedWeakSup_eq_weakLpNorm]
  exact apply_nonneg (TauCeti.weakLpNorm (𝕜 := ℂ) p) _

theorem le_weightedWeakSup {U : Opens E} (v : HolomorphicWeight U) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {n : ℕ} (lam : Fin n → ℂ) (x : Fin n → U)
    {g : WeightedHolomorphic v ℂ} (hg : ‖g‖ ≤ 1) :
    ‖WithLp.toLp p (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • g (x i))‖ ≤
      weightedWeakSup v p lam x := by
  rw [weightedWeakSup_eq_weakLpNorm, TauCeti.weakLpNorm_eq_sSup]
  refine le_csSup ?_ ?_
  · refine ⟨TauCeti.weakLpNorm (𝕜 := ℂ) p (canonicalWeightedFamily v lam x), ?_⟩
    rintro _ ⟨φ, hφ, rfl⟩
    calc ‖WithLp.toLp p (fun i ↦ φ (canonicalWeightedFamily v lam x i))‖
        ≤ TauCeti.weakLpNorm (𝕜 := ℂ) p (canonicalWeightedFamily v lam x) * ‖φ‖ :=
          TauCeti.norm_eval_le_weakLpNorm p (canonicalWeightedFamily v lam x) φ
      _ ≤ TauCeti.weakLpNorm (𝕜 := ℂ) p (canonicalWeightedFamily v lam x) * 1 :=
          mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hφ)
            (apply_nonneg (TauCeti.weakLpNorm (𝕜 := ℂ) p) _)
      _ = TauCeti.weakLpNorm (𝕜 := ℂ) p (canonicalWeightedFamily v lam x) := mul_one _
  · refine ⟨predualDualEquiv v g, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
      exact hg
    · have hev : (fun i : Fin n ↦ predualDualEquiv v g (canonicalWeightedFamily v lam x i)) =
          (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • g (x i)) := by
        funext i
        simp [canonicalWeightedFamily, predualDualEquiv_apply, canonicalMap_apply_coe,
          evalFunctional_apply, smul_eq_mul]
      exact congrArg (fun u ↦ ‖WithLp.toLp p u‖) hev

theorem weightedWeakSup_le {U : Opens E} (v : HolomorphicWeight U) (p : ℝ≥0∞)
    {n : ℕ} (lam : Fin n → ℂ) (x : Fin n → U) {B : ℝ}
    (hB : ∀ g : WeightedHolomorphic v ℂ, ‖g‖ ≤ 1 →
      ‖WithLp.toLp p (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • g (x i))‖ ≤ B) :
    weightedWeakSup v p lam x ≤ B := by
  have hnonempty : Nonempty (Metric.closedBall (0 : WeightedHolomorphic v ℂ) 1) :=
    ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  exact ciSup_le fun g ↦ hB g.1 (mem_closedBall_zero_iff.1 g.2)

/-- A weighted holomorphic mapping $f \in \mathcal{H}_v(U, F)$ is $p$-summing weighted
holomorphic ($1 \le p \le \infty$) if there exists $C \ge 0$ such that for all $n \in \mathbb{N}$,
$\lambda_1, \dots, \lambda_n \in \mathbb{C}$, and $x_1, \dots, x_n \in U$,
$$\|(\lambda_i v(x_i) f(x_i))_{i=1}^n\|_{\ell_p^n} \le
  C \sup_{g \in B_{\mathcal{H}_v(U)}} \|(\lambda_i v(x_i) g(x_i))_{i=1}^n\|_{\ell_p^n}.$$ -/
@[nolint unusedArguments]
def IsWeightedHolomorphicSumming {U : Opens E} {v : HolomorphicWeight U} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : WeightedHolomorphic v F) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (lam : Fin n → ℂ) (x : Fin n → U),
    ‖WithLp.toLp p (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • f (x i))‖ ≤
      C * weightedWeakSup v p lam x

theorem isWeightedHolomorphicSumming_of_bound {U : Opens E} {v : HolomorphicWeight U}
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {f : WeightedHolomorphic v F} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (n : ℕ) (lam : Fin n → ℂ) (x : Fin n → U),
      ‖WithLp.toLp p (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • f (x i))‖ ≤
        C * weightedWeakSup v p lam x) :
    IsWeightedHolomorphicSumming p f :=
  ⟨C, hC0, hC⟩

/-- The $p$-summing weighted holomorphic norm $\pi_p^{\mathcal{H}_v}(f)$, defined as the infimum
of all constants $C \ge 0$ witnessing `IsWeightedHolomorphicSumming p f`. -/
@[nolint unusedArguments]
def weightedHolomorphicSummingNorm {U : Opens E} {v : HolomorphicWeight U} (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (f : WeightedHolomorphic v F) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∀ (n : ℕ) (lam : Fin n → ℂ) (x : Fin n → U),
    ‖WithLp.toLp p (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • f (x i))‖ ≤
      C * weightedWeakSup v p lam x}

theorem weightedHolomorphicSummingNorm_nonneg {U : Opens E} {v : HolomorphicWeight U}
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : WeightedHolomorphic v F) :
    0 ≤ weightedHolomorphicSummingNorm p f :=
  Real.sInf_nonneg fun _ hC ↦ hC.1

theorem weightedHolomorphicSummingNorm_le {U : Opens E} {v : HolomorphicWeight U}
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {f : WeightedHolomorphic v F} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (n : ℕ) (lam : Fin n → ℂ) (x : Fin n → U),
      ‖WithLp.toLp p (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • f (x i))‖ ≤
        C * weightedWeakSup v p lam x) :
    weightedHolomorphicSummingNorm p f ≤ C :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hC0, hC⟩

/-- The defining $p$-summing weighted holomorphic inequality holds with constant
$C = \pi_p^{\mathcal{H}_v}(f)$ whenever $f \in \Pi_p^{\mathcal{H}_v}(U, F)$. -/
theorem norm_toLp_le_weightedHolomorphicSummingNorm {U : Opens E} {v : HolomorphicWeight U}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : WeightedHolomorphic v F}
    (hf : IsWeightedHolomorphicSumming p f) {n : ℕ} (lam : Fin n → ℂ) (x : Fin n → U) :
    ‖WithLp.toLp p (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • f (x i))‖ ≤
      weightedHolomorphicSummingNorm p f * weightedWeakSup v p lam x := by
  by_cases hw : weightedWeakSup v p lam x = 0
  · obtain ⟨C, _, hC⟩ := hf
    have h0 := hC n lam x
    rw [hw, mul_zero] at h0
    rw [hw, mul_zero]
    exact h0
  · have hw_pos : 0 < weightedWeakSup v p lam x :=
      lt_of_le_of_ne (weightedWeakSup_nonneg v p lam x) (Ne.symm hw)
    rw [← div_le_iff₀ hw_pos]
    refine le_csInf hf ?_
    rintro C ⟨_, hC⟩
    exact (div_le_iff₀ hw_pos).2 (hC n lam x)

/-- Every $p$-summing weighted holomorphic mapping satisfies
$\|f\|_v \le \pi_p^{\mathcal{H}_v}(f)$. -/
theorem norm_le_weightedHolomorphicSummingNorm {U : Opens E} {v : HolomorphicWeight U}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : WeightedHolomorphic v F}
    (hf : IsWeightedHolomorphicSumming p f) :
    ‖f‖ ≤ weightedHolomorphicSummingNorm p f := by
  rw [WeightedHolomorphic.norm_le_iff (weightedHolomorphicSummingNorm_nonneg p f)]
  intro x
  have h1 := norm_toLp_le_weightedHolomorphicSummingNorm hf (fun _ : Fin 1 ↦ (1 : ℂ)) (fun _ ↦ x)
  have hL : ‖WithLp.toLp p (fun _ : Fin 1 ↦ ((1 : ℂ) * (v x : ℂ)) • f x)‖ = v x * ‖f x‖ := by
    rw [← PiLp.norm_apply_eq_norm (WithLp.toLp p (fun _ : Fin 1 ↦ ((1 : ℂ) * (v x : ℂ)) • f x))
      (0 : Fin 1)]
    simp [norm_smul, Real.norm_of_nonneg (v.pos x).le]
  have hR : weightedWeakSup v p (fun _ : Fin 1 ↦ (1 : ℂ)) (fun _ ↦ x) ≤ 1 := by
    have : Nonempty (Metric.closedBall (0 : WeightedHolomorphic v ℂ) 1) :=
      ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
    refine ciSup_le fun g ↦ ?_
    rw [← PiLp.norm_apply_eq_norm
      (WithLp.toLp p (fun _ : Fin 1 ↦ ((1 : ℂ) * (v x : ℂ)) • g.1 x)) (0 : Fin 1)]
    simp only [one_mul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (v.pos x).le]
    exact (g.1.weighted_norm_apply_le x).trans (mem_closedBall_zero_iff.1 g.2)
  rw [hL] at h1
  exact h1.trans ((mul_le_mul_of_nonneg_left hR
    (weightedHolomorphicSummingNorm_nonneg p f)).trans_eq (mul_one _))

private lemma top_bound_aux {U : Opens E} {v : HolomorphicWeight U}
    (f : WeightedHolomorphic v F) (n : ℕ) (lam : Fin n → ℂ) (x : Fin n → U) :
    ‖WithLp.toLp ∞ (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • f (x i))‖ ≤
      ‖f‖ * weightedWeakSup v ∞ lam x := by
  rcases eq_or_ne n 0 with rfl | hn
  · have h0 : WithLp.toLp ∞ (fun i : Fin 0 ↦ (lam i * (v (x i) : ℂ)) • f (x i)) = 0 := by
      ext i; exact Fin.elim0 i
    rw [h0, norm_zero]
    exact mul_nonneg f.norm_nonneg (weightedWeakSup_nonneg v ∞ lam x)
  · by_cases hf0 : ‖f‖ = 0
    · have hf : f = 0 := norm_eq_zero.1 hf0
      have h0 : WithLp.toLp ∞ (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • f (x i)) = 0 := by
        ext i; simp [hf]
      rw [h0, norm_zero, hf0, zero_mul]
    · have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne f.norm_nonneg (Ne.symm hf0)
      have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hn)
      rw [PiLp.norm_eq_ciSup]
      refine ciSup_le fun i ↦ ?_
      by_cases hxi : f (x i) = 0
      · simp only [hxi, smul_zero, norm_zero]
        exact mul_nonneg f.norm_nonneg (weightedWeakSup_nonneg v ∞ lam x)
      · obtain ⟨φ, hφ_norm, hφ_apply⟩ := exists_dual_vector ℂ (f (x i)) (norm_ne_zero_iff.2 hxi)
        let g : WeightedHolomorphic v ℂ := ((‖f‖ : ℂ)⁻¹) • postcomp φ f
        have hg_norm : ‖g‖ ≤ 1 := by
          rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hf_pos.le]
          calc ‖f‖⁻¹ * ‖postcomp φ f‖
              ≤ ‖f‖⁻¹ * (‖φ‖ * ‖f‖) :=
                mul_le_mul_of_nonneg_left (norm_postcomp_apply_le φ f) (inv_nonneg.2 hf_pos.le)
            _ = ‖f‖⁻¹ * (1 * ‖f‖) := by rw [hφ_norm]
            _ = 1 := by field_simp [hf_pos.ne']
        have hg_val : ‖g (x i)‖ = ‖f‖⁻¹ * ‖f (x i)‖ := by
          simp [g, hφ_apply]
        have hnorm_i : ‖(lam i * (v (x i) : ℂ)) • f (x i)‖ =
            ‖f‖ * ‖(lam i * (v (x i) : ℂ)) • g (x i)‖ := by
          simp only [norm_smul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (v.pos (x i)).le, hg_val]
          field_simp [hf_pos.ne']
        rw [hnorm_i]
        refine mul_le_mul_of_nonneg_left ?_ hf_pos.le
        calc ‖(lam i * (v (x i) : ℂ)) • g (x i)‖
            ≤ ‖WithLp.toLp ∞ (fun j : Fin n ↦ (lam j * (v (x j) : ℂ)) • g (x j))‖ :=
              PiLp.norm_apply_le
                (WithLp.toLp ∞ (fun j : Fin n ↦ (lam j * (v (x j) : ℂ)) • g (x j))) i
          _ ≤ weightedWeakSup v ∞ lam x := le_weightedWeakSup v ∞ lam x hg_norm

/-- Coincidence at $p = \infty$: every $f \in \mathcal{H}_v(U, F)$ is $\infty$-summing weighted
holomorphic with $\pi_\infty^{\mathcal{H}_v}(f) = \|f\|_v$. -/
theorem isWeightedHolomorphicSumming_top {U : Opens E} {v : HolomorphicWeight U}
    (f : WeightedHolomorphic v F) : IsWeightedHolomorphicSumming ∞ f :=
  ⟨‖f‖, f.norm_nonneg, top_bound_aux f⟩

@[simp]
theorem weightedHolomorphicSummingNorm_top {U : Opens E} {v : HolomorphicWeight U}
    (f : WeightedHolomorphic v F) : weightedHolomorphicSummingNorm ∞ f = ‖f‖ :=
  le_antisymm (weightedHolomorphicSummingNorm_le ∞ f.norm_nonneg (top_bound_aux f))
    (norm_le_weightedHolomorphicSummingNorm (isWeightedHolomorphicSumming_top f))

/-- Bounded-weight criterion: if $0 < N \le v(x) \le M$ on $U$, every
$f \in \mathcal{H}_v(U, F)$ is $p$-summing weighted holomorphic with
$\pi_p^{\mathcal{H}_v}(f) \le (M / N) \|f\|_v$. -/
theorem isWeightedHolomorphicSumming_of_bounded_weight {U : Opens E} {v : HolomorphicWeight U}
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {N M : ℝ} (hN : 0 < N) (hM : 0 < M)
    (hvN : ∀ x : U, N ≤ v x) (hvM : ∀ x : U, v x ≤ M)
    (f : WeightedHolomorphic v F) :
    IsWeightedHolomorphicSumming p f ∧
      weightedHolomorphicSummingNorm p f ≤ (M / N) * ‖f‖ := by
  let g₀ : WeightedHolomorphic v ℂ :=
    WeightedHolomorphic.of v (fun _ ↦ ((M : ℂ)⁻¹))
      (differentiableOn_const ((M : ℂ)⁻¹) (s := (U : Set E))) 1 fun x ↦ by
        simp only [norm_inv, Complex.norm_real, Real.norm_of_nonneg hM.le]
        calc v x * M⁻¹ ≤ M * M⁻¹ := mul_le_mul_of_nonneg_right (hvM x) (inv_nonneg.2 hM.le)
          _ = 1 := mul_inv_cancel₀ hM.ne'
  have hg₀_apply : ∀ x : U, g₀ x = (M : ℂ)⁻¹ :=
    fun x ↦ WeightedHolomorphic.of_apply _ _ _ _ _ x
  have hg₀_norm : ‖g₀‖ ≤ 1 := by
    rw [WeightedHolomorphic.norm_le_iff zero_le_one]
    intro x
    rw [hg₀_apply]
    simp only [norm_inv, Complex.norm_real, Real.norm_of_nonneg hM.le]
    calc v x * M⁻¹ ≤ M * M⁻¹ := mul_le_mul_of_nonneg_right (hvM x) (inv_nonneg.2 hM.le)
      _ = 1 := mul_inv_cancel₀ hM.ne'
  have hbound : ∀ (n : ℕ) (lam : Fin n → ℂ) (x : Fin n → U),
      ‖WithLp.toLp p (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • f (x i))‖ ≤
        ((M / N) * ‖f‖) * weightedWeakSup v p lam x := by
    intro n lam x
    have hcoord : ∀ i : Fin n,
        ‖(lam i * (v (x i) : ℂ)) • f (x i)‖ ≤
          ((M / N) * ‖f‖) * ‖(lam i * (v (x i) : ℂ)) • g₀ (x i)‖ := by
      intro i
      rw [hg₀_apply]
      simp only [norm_smul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (v.pos (x i)).le, norm_inv, Real.norm_of_nonneg hM.le]
      have h1 : v (x i) * ‖f (x i)‖ ≤ ‖f‖ := f.weighted_norm_apply_le (x i)
      have h2 : ‖f (x i)‖ ≤ ‖f‖ / N := by
        rw [le_div_iff₀ hN, mul_comm]
        exact (mul_le_mul_of_nonneg_right (hvN (x i)) (_root_.norm_nonneg _)).trans h1
      calc ‖lam i‖ * v (x i) * ‖f (x i)‖
          ≤ ‖lam i‖ * v (x i) * (‖f‖ / N) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg (_root_.norm_nonneg _) (v.pos (x i)).le)
        _ = (M / N * ‖f‖) * (‖lam i‖ * v (x i) * M⁻¹) := by field_simp [hN.ne', hM.ne']
    have hnorm_mono :
        ‖WithLp.toLp p (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • f (x i))‖ ≤
          ‖WithLp.toLp p (fun i : Fin n ↦
            ((M / N) * ‖f‖) • ((lam i * (v (x i) : ℂ)) • g₀ (x i)))‖ := by
      refine PiLp.norm_mono fun i ↦ ?_
      rw [PiLp.toLp_apply, PiLp.toLp_apply]
      have hpos_c : 0 ≤ (M / N) * ‖f‖ := mul_nonneg (div_nonneg hM.le hN.le) f.norm_nonneg
      calc ‖(lam i * (v (x i) : ℂ)) • f (x i)‖
          ≤ ((M / N) * ‖f‖) * ‖(lam i * (v (x i) : ℂ)) • g₀ (x i)‖ := hcoord i
        _ = ‖((M / N) * ‖f‖) • ((lam i * (v (x i) : ℂ)) • g₀ (x i))‖ := by
            symm
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos_c]
    have hsmul :
        ‖WithLp.toLp p (fun i : Fin n ↦
          ((M / N) * ‖f‖) • ((lam i * (v (x i) : ℂ)) • g₀ (x i)))‖ =
          ((M / N) * ‖f‖) *
            ‖WithLp.toLp p (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • g₀ (x i))‖ := by
      have heq : (WithLp.toLp p (fun i : Fin n ↦
          ((M / N) * ‖f‖) • ((lam i * (v (x i) : ℂ)) • g₀ (x i)))) =
          ((M / N) * ‖f‖) • WithLp.toLp p (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • g₀ (x i)) :=
        rfl
      rw [heq, norm_smul, Real.norm_of_nonneg (mul_nonneg (div_nonneg hM.le hN.le) f.norm_nonneg)]
    exact hnorm_mono.trans (hsmul.le.trans (mul_le_mul_of_nonneg_left
      (le_weightedWeakSup v p lam x hg₀_norm) (mul_nonneg (div_nonneg hM.le hN.le) f.norm_nonneg)))
  exact ⟨⟨(M / N) * ‖f‖, mul_nonneg (div_nonneg hM.le hN.le) f.norm_nonneg, hbound⟩,
    weightedHolomorphicSummingNorm_le p (mul_nonneg (div_nonneg hM.le hN.le) f.norm_nonneg) hbound⟩

/-- Membership and norm bound from the $p$-summing inequality on a holomorphic map: any
$f \in \mathcal{H}(U, F)$ satisfying the $p$-summing weighted inequality with constant $C \ge 0$
lies in $\mathcal{H}_v(U, F)$ with $\|f\|_v \le C$, and is $p$-summing weighted holomorphic with
$\pi_p^{\mathcal{H}_v}(f) \le C$. -/
theorem weightedHolomorphic_of_summing_bound {U : Opens E} {v : HolomorphicWeight U}
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : E → F) (hf : DifferentiableOn ℂ f U)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (n : ℕ) (lam : Fin n → ℂ) (x : Fin n → U),
      ‖WithLp.toLp p (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • f (x i).1)‖ ≤
        C * weightedWeakSup v p lam x) :
    ∃ fHv : WeightedHolomorphic v F,
      (∀ x : U, fHv x = f x.1) ∧ IsWeightedHolomorphicSumming p fHv ∧
        ‖fHv‖ ≤ weightedHolomorphicSummingNorm p fHv ∧
        weightedHolomorphicSummingNorm p fHv ≤ C := by
  have hpt : ∀ x : U, v x * ‖f x.1‖ ≤ C := fun x ↦ by
    have h1 := hC 1 (fun _ ↦ (1 : ℂ)) (fun _ ↦ x)
    have hL : ‖WithLp.toLp p (fun _ : Fin 1 ↦ ((1 : ℂ) * (v x : ℂ)) • f x.1)‖ =
        v x * ‖f x.1‖ := by
      rw [← PiLp.norm_apply_eq_norm
        (WithLp.toLp p (fun _ : Fin 1 ↦ ((1 : ℂ) * (v x : ℂ)) • f x.1)) (0 : Fin 1)]
      simp [norm_smul, Real.norm_of_nonneg (v.pos x).le]
    have hR : weightedWeakSup v p (fun _ : Fin 1 ↦ (1 : ℂ)) (fun _ ↦ x) ≤ 1 := by
      refine weightedWeakSup_le v p _ _ fun g hg ↦ ?_
      rw [← PiLp.norm_apply_eq_norm
        (WithLp.toLp p (fun _ : Fin 1 ↦ ((1 : ℂ) * (v x : ℂ)) • g x)) (0 : Fin 1)]
      simp only [one_mul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (v.pos x).le]
      exact (g.weighted_norm_apply_le x).trans hg
    rw [hL] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left hR hC0).trans_eq (mul_one C))
  let fHv : WeightedHolomorphic v F := WeightedHolomorphic.of v f hf C hpt
  have hf_eq : ∀ x : U, fHv x = f x.1 := fun x ↦ WeightedHolomorphic.of_apply v f hf C hpt x
  have hsum : IsWeightedHolomorphicSumming p fHv := by
    refine isWeightedHolomorphicSumming_of_bound p hC0 fun n lam x ↦ ?_
    simpa only [hf_eq] using hC n lam x
  have hnorm_le : weightedHolomorphicSummingNorm p fHv ≤ C := by
    refine weightedHolomorphicSummingNorm_le p hC0 fun n lam x ↦ ?_
    simpa only [hf_eq] using hC n lam x
  exact ⟨fHv, hf_eq, hsum, norm_le_weightedHolomorphicSummingNorm hsum, hnorm_le⟩

/-- Transfer from linearizations: if $T_f : \mathcal{G}_v(U) \to F$ is $p$-summing,
then $f$ is $p$-summing weighted holomorphic with $\pi_p^{\mathcal{H}_v}(f) \le \pi_p(T_f)$. -/
theorem isWeightedHolomorphicSumming_of_linearization [CompleteSpace F] {U : Opens E}
    {v : HolomorphicWeight U} {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : WeightedHolomorphic v F)
    (hTf : (linearization f).summingENorm p ≠ ∞) :
    IsWeightedHolomorphicSumming p f ∧
      weightedHolomorphicSummingNorm p f ≤ ((linearization f).summingENorm p).toReal := by
  have hle : (linearization f).summingENorm p ≤
      ENNReal.ofReal ((linearization f).summingENorm p).toReal := by
    rw [ENNReal.ofReal_toReal hTf]
  have hbound : ∀ (n : ℕ) (lam : Fin n → ℂ) (x : Fin n → U),
      ‖WithLp.toLp p (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • f (x i))‖ ≤
        ((linearization f).summingENorm p).toReal * weightedWeakSup v p lam x := by
    intro n lam x
    have hev : (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • f (x i)) =
        (fun i : Fin n ↦ linearization f (canonicalWeightedFamily v lam x i)) := by
      funext i
      simp [canonicalWeightedFamily]
    rw [hev, weightedWeakSup_eq_weakLpNorm]
    exact (ContinuousLinearMap.summingENorm_le_ofReal_iff ENNReal.toReal_nonneg).1 hle n
      (canonicalWeightedFamily v lam x)
  exact ⟨⟨_, ENNReal.toReal_nonneg, hbound⟩,
    weightedHolomorphicSummingNorm_le p ENNReal.toReal_nonneg hbound⟩

/-- Norm bound $\pi_p^{\mathcal{H}_v}(f) \le \pi_p(T_f)$ for linearizations. -/
theorem weightedHolomorphicSummingNorm_le_linearization [CompleteSpace F] {U : Opens E}
    {v : HolomorphicWeight U} {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : WeightedHolomorphic v F)
    (hTf : (linearization f).summingENorm p ≠ ∞) :
    weightedHolomorphicSummingNorm p f ≤ ((linearization f).summingENorm p).toReal :=
  (isWeightedHolomorphicSumming_of_linearization f hTf).2

/-- Postcomposition with a $p$-summing operator: if $f \in \mathcal{H}_v(U, F)$ and
$S \in \Pi_p(F, G)$, then $S \circ f \in \Pi_p^{\mathcal{H}_v}(U, G)$ with
$\pi_p^{\mathcal{H}_v}(S \circ f) \le \pi_p(S) \|f\|_v$. -/
theorem isWeightedHolomorphicSumming_postcomp_of_summing [CompleteSpace F] [CompleteSpace G]
    {U : Opens E} {v : HolomorphicWeight U} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : WeightedHolomorphic v F) {S : F →L[ℂ] G} (hS : S.summingENorm p ≠ ∞) :
    IsWeightedHolomorphicSumming p (postcomp S f) ∧
      weightedHolomorphicSummingNorm p (postcomp S f) ≤ (S.summingENorm p).toReal * ‖f‖ := by
  have hlin : (linearization (postcomp S f)).summingENorm p ≤
      ENNReal.ofReal ((S.summingENorm p).toReal * ‖f‖) := by
    rw [linearization_postcomp]
    calc (S.comp (linearization f)).summingENorm p
        ≤ S.summingENorm p * ‖linearization f‖ₑ :=
          ContinuousLinearMap.summingENorm_comp_right_le S (linearization f)
      _ = ENNReal.ofReal (S.summingENorm p).toReal * ENNReal.ofReal ‖f‖ := by
          rw [ENNReal.ofReal_toReal hS, ← ofReal_norm, norm_linearization]
      _ = ENNReal.ofReal ((S.summingENorm p).toReal * ‖f‖) :=
          (ENNReal.ofReal_mul ENNReal.toReal_nonneg).symm
  have hne : (linearization (postcomp S f)).summingENorm p ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlin
  obtain ⟨hs, hnorm⟩ := isWeightedHolomorphicSumming_of_linearization (postcomp S f) hne
  refine ⟨hs, hnorm.trans ?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg f.norm_nonneg))

/-- Postcomposition norm bound $\pi_p^{\mathcal{H}_v}(S \circ f) \le \pi_p(S) \|f\|_v$. -/
theorem weightedHolomorphicSummingNorm_postcomp_le [CompleteSpace F] [CompleteSpace G]
    {U : Opens E} {v : HolomorphicWeight U} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : WeightedHolomorphic v F) {S : F →L[ℂ] G} (hS : S.summingENorm p ≠ ∞) :
    weightedHolomorphicSummingNorm p (postcomp S f) ≤ (S.summingENorm p).toReal * ‖f‖ :=
  (isWeightedHolomorphicSumming_postcomp_of_summing f hS).2

end SummingDefinition

section BanachIdealProperty

variable {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The zero weighted holomorphic mapping is $p$-summing with norm $0$. -/
theorem isWeightedHolomorphicSumming_zero {U : Opens E} (v : HolomorphicWeight U) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : IsWeightedHolomorphicSumming p (0 : WeightedHolomorphic v F) := by
  refine ⟨0, le_rfl, fun n lam x ↦ ?_⟩
  have h0 : WithLp.toLp p (fun i : Fin n ↦
      (lam i * (v (x i) : ℂ)) • (0 : WeightedHolomorphic v F) (x i)) = 0 := by
    ext i; simp
  rw [h0, norm_zero, zero_mul]

@[simp]
theorem weightedHolomorphicSummingNorm_zero {U : Opens E} (v : HolomorphicWeight U) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : weightedHolomorphicSummingNorm p (0 : WeightedHolomorphic v F) = 0 := by
  refine le_antisymm ?_ (weightedHolomorphicSummingNorm_nonneg p _)
  refine weightedHolomorphicSummingNorm_le p le_rfl fun n lam x ↦ ?_
  have h0 : WithLp.toLp p (fun i : Fin n ↦
      (lam i * (v (x i) : ℂ)) • (0 : WeightedHolomorphic v F) (x i)) = 0 := by
    ext i; simp
  rw [h0, norm_zero, zero_mul]

/-- Subadditivity of $\pi_p^{\mathcal{H}_v}$ on $p$-summing weighted holomorphic mappings. -/
theorem isWeightedHolomorphicSumming_add {U : Opens E} {v : HolomorphicWeight U} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {f₁ f₂ : WeightedHolomorphic v F}
    (hf₁ : IsWeightedHolomorphicSumming p f₁) (hf₂ : IsWeightedHolomorphicSumming p f₂) :
    IsWeightedHolomorphicSumming p (f₁ + f₂) ∧
      weightedHolomorphicSummingNorm p (f₁ + f₂) ≤
        weightedHolomorphicSummingNorm p f₁ + weightedHolomorphicSummingNorm p f₂ := by
  have hC : 0 ≤ weightedHolomorphicSummingNorm p f₁ + weightedHolomorphicSummingNorm p f₂ :=
    add_nonneg (weightedHolomorphicSummingNorm_nonneg p f₁)
      (weightedHolomorphicSummingNorm_nonneg p f₂)
  have hbound : ∀ (n : ℕ) (lam : Fin n → ℂ) (x : Fin n → U),
      ‖WithLp.toLp p (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • (f₁ + f₂) (x i))‖ ≤
        (weightedHolomorphicSummingNorm p f₁ + weightedHolomorphicSummingNorm p f₂) *
          weightedWeakSup v p lam x := by
    intro n lam x
    have heq : WithLp.toLp p (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • (f₁ + f₂) (x i)) =
        WithLp.toLp p (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • f₁ (x i)) +
          WithLp.toLp p (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • f₂ (x i)) := by
      ext i; simp [smul_add]
    rw [heq]
    calc ‖WithLp.toLp p (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • f₁ (x i)) +
            WithLp.toLp p (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • f₂ (x i))‖
        ≤ ‖WithLp.toLp p (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • f₁ (x i))‖ +
            ‖WithLp.toLp p (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • f₂ (x i))‖ :=
          norm_add_le _ _
      _ ≤ weightedHolomorphicSummingNorm p f₁ * weightedWeakSup v p lam x +
            weightedHolomorphicSummingNorm p f₂ * weightedWeakSup v p lam x :=
          add_le_add (norm_toLp_le_weightedHolomorphicSummingNorm hf₁ lam x)
            (norm_toLp_le_weightedHolomorphicSummingNorm hf₂ lam x)
      _ = (weightedHolomorphicSummingNorm p f₁ + weightedHolomorphicSummingNorm p f₂) *
            weightedWeakSup v p lam x := by ring
  exact ⟨⟨_, hC, hbound⟩, weightedHolomorphicSummingNorm_le p hC hbound⟩

/-- Scalar homogeneity of $\pi_p^{\mathcal{H}_v}$ on $p$-summing weighted holomorphic mappings. -/
theorem isWeightedHolomorphicSumming_smul {U : Opens E} {v : HolomorphicWeight U} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (c : ℂ) {f : WeightedHolomorphic v F}
    (hf : IsWeightedHolomorphicSumming p f) :
    IsWeightedHolomorphicSumming p (c • f) ∧
      weightedHolomorphicSummingNorm p (c • f) = ‖c‖ * weightedHolomorphicSummingNorm p f := by
  have hle_of : ∀ (a : ℂ) (g : WeightedHolomorphic v F), IsWeightedHolomorphicSumming p g →
      IsWeightedHolomorphicSumming p (a • g) ∧
        weightedHolomorphicSummingNorm p (a • g) ≤ ‖a‖ * weightedHolomorphicSummingNorm p g := by
    intro a g hg
    have hC : 0 ≤ ‖a‖ * weightedHolomorphicSummingNorm p g :=
      mul_nonneg (_root_.norm_nonneg a) (weightedHolomorphicSummingNorm_nonneg p g)
    have hbound : ∀ (n : ℕ) (lam : Fin n → ℂ) (x : Fin n → U),
        ‖WithLp.toLp p (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • (a • g) (x i))‖ ≤
          (‖a‖ * weightedHolomorphicSummingNorm p g) * weightedWeakSup v p lam x := by
      intro n lam x
      have heq : WithLp.toLp p (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • (a • g) (x i)) =
          a • WithLp.toLp p (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • g (x i)) := by
        ext i; simp [smul_smul, mul_comm]
      rw [heq, norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_toLp_le_weightedHolomorphicSummingNorm hg lam x)
        (_root_.norm_nonneg a)
    exact ⟨⟨_, hC, hbound⟩, weightedHolomorphicSummingNorm_le p hC hbound⟩
  obtain ⟨hsmul, hle⟩ := hle_of c f hf
  refine ⟨hsmul, le_antisymm hle ?_⟩
  by_cases hc : c = 0
  · simp [hc]
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.2 hc
    have hinv := (hle_of c⁻¹ (c • f) hsmul).2
    rw [inv_smul_smul₀ hc, norm_inv] at hinv
    calc ‖c‖ * weightedHolomorphicSummingNorm p f
        ≤ ‖c‖ * (‖c‖⁻¹ * weightedHolomorphicSummingNorm p (c • f)) :=
          mul_le_mul_of_nonneg_left hinv hc_pos.le
      _ = weightedHolomorphicSummingNorm p (c • f) := by field_simp [hc_pos.ne']

end BanachIdealProperty

section BanachIdealSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The Banach space $(\Pi_p^{\mathcal{H}_v}(U, F), \pi_p^{\mathcal{H}_v})$ of $p$-summing
weighted holomorphic mappings. -/
structure WeightedHolomorphicSumming {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)] where
  /-- Underlying weighted holomorphic mapping in $\mathcal{H}_v(U, F)$. -/
  toWeightedHolomorphic : WeightedHolomorphic v F
  /-- Proof that `toWeightedHolomorphic` is $p$-summing weighted holomorphic. -/
  isSumming : IsWeightedHolomorphicSumming p toWeightedHolomorphic

@[ext]
theorem WeightedHolomorphicSumming.ext {U : Opens E} {v : HolomorphicWeight U} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f₁ f₂ : WeightedHolomorphicSumming v F p}
    (h : f₁.toWeightedHolomorphic = f₂.toWeightedHolomorphic) : f₁ = f₂ := by
  cases f₁; cases f₂; congr

/-- Function coercion from `WeightedHolomorphicSumming v F p` to `U → F`. -/
instance {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    CoeFun (WeightedHolomorphicSumming v F p) (fun _ ↦ U → F) where
  coe f := f.toWeightedHolomorphic

/-- Zero element of `WeightedHolomorphicSumming v F p`. -/
instance {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Zero (WeightedHolomorphicSumming v F p) where
  zero := ⟨0, isWeightedHolomorphicSumming_zero v p⟩

/-- Pointwise addition on `WeightedHolomorphicSumming v F p`. -/
instance {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Add (WeightedHolomorphicSumming v F p) where
  add f₁ f₂ :=
    ⟨f₁.toWeightedHolomorphic + f₂.toWeightedHolomorphic,
      (isWeightedHolomorphicSumming_add f₁.isSumming f₂.isSumming).1⟩

/-- Pointwise negation on `WeightedHolomorphicSumming v F p`. -/
instance {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Neg (WeightedHolomorphicSumming v F p) where
  neg f :=
    ⟨-f.toWeightedHolomorphic, by
      simpa only [neg_one_smul] using
        (isWeightedHolomorphicSumming_smul (-1 : ℂ) f.isSumming).1⟩

/-- Pointwise subtraction on `WeightedHolomorphicSumming v F p`. -/
instance {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Sub (WeightedHolomorphicSumming v F p) where
  sub f₁ f₂ :=
    ⟨f₁.toWeightedHolomorphic - f₂.toWeightedHolomorphic, by
      rw [sub_eq_add_neg]
      have hneg : IsWeightedHolomorphicSumming p (-f₂.toWeightedHolomorphic) := by
        simpa only [neg_one_smul] using
          (isWeightedHolomorphicSumming_smul (-1 : ℂ) f₂.isSumming).1
      exact (isWeightedHolomorphicSumming_add f₁.isSumming hneg).1⟩

/-- Complex scalar multiplication on `WeightedHolomorphicSumming v F p`. -/
instance {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    SMul ℂ (WeightedHolomorphicSumming v F p) where
  smul c f :=
    ⟨c • f.toWeightedHolomorphic, (isWeightedHolomorphicSumming_smul c f.isSumming).1⟩

/-- Additive commutative group structure on `WeightedHolomorphicSumming v F p`. -/
instance {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    AddCommGroup (WeightedHolomorphicSumming v F p) where
  add_assoc _ _ _ := WeightedHolomorphicSumming.ext (add_assoc _ _ _)
  zero_add _ := WeightedHolomorphicSumming.ext (zero_add _)
  add_zero _ := WeightedHolomorphicSumming.ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := WeightedHolomorphicSumming.ext (neg_add_cancel _)
  add_comm _ _ := WeightedHolomorphicSumming.ext (add_comm _ _)
  sub_eq_add_neg _ _ := WeightedHolomorphicSumming.ext (sub_eq_add_neg _ _)

/-- Complex vector space structure on `WeightedHolomorphicSumming v F p`. -/
instance {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Module ℂ (WeightedHolomorphicSumming v F p) where
  one_smul _ := WeightedHolomorphicSumming.ext (one_smul _ _)
  mul_smul _ _ _ := WeightedHolomorphicSumming.ext (mul_smul _ _ _)
  smul_zero _ := WeightedHolomorphicSumming.ext (smul_zero _)
  smul_add _ _ _ := WeightedHolomorphicSumming.ext (smul_add _ _ _)
  add_smul _ _ _ := WeightedHolomorphicSumming.ext (add_smul _ _ _)
  zero_smul _ := WeightedHolomorphicSumming.ext (zero_smul _ _)

/-- The $p$-summing weighted holomorphic norm $\pi_p^{\mathcal{H}_v}$ on
`WeightedHolomorphicSumming v F p`. -/
instance {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Norm (WeightedHolomorphicSumming v F p) where
  norm f := weightedHolomorphicSummingNorm p f.toWeightedHolomorphic

theorem WeightedHolomorphicSumming.norm_def {U : Opens E} {v : HolomorphicWeight U} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : WeightedHolomorphicSumming v F p) :
    ‖f‖ = weightedHolomorphicSummingNorm p f.toWeightedHolomorphic :=
  rfl

theorem WeightedHolomorphicSumming.norm_toWeightedHolomorphic_le {U : Opens E}
    {v : HolomorphicWeight U} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : WeightedHolomorphicSumming v F p) :
    ‖f.toWeightedHolomorphic‖ ≤ ‖f‖ :=
  norm_le_weightedHolomorphicSummingNorm f.isSumming

/-- Normed additive commutative group structure on `WeightedHolomorphicSumming v F p`. -/
instance {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    NormedAddCommGroup (WeightedHolomorphicSumming v F p) :=
  NormedAddCommGroup.ofCore
    { norm_nonneg f := weightedHolomorphicSummingNorm_nonneg p f.toWeightedHolomorphic
      norm_eq_zero_iff {f} := by
        refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; exact weightedHolomorphicSummingNorm_zero v p⟩
        have h1 : ‖f.toWeightedHolomorphic‖ ≤ 0 :=
          f.norm_toWeightedHolomorphic_le.trans_eq h
        have h2 : f.toWeightedHolomorphic = 0 :=
          norm_eq_zero.1 (le_antisymm h1 f.toWeightedHolomorphic.norm_nonneg)
        exact WeightedHolomorphicSumming.ext h2
      norm_smul (c : ℂ) f :=
        (isWeightedHolomorphicSumming_smul c f.isSumming).2
      norm_triangle f₁ f₂ :=
        (isWeightedHolomorphicSumming_add f₁.isSumming f₂.isSumming).2 }

/-- Complex normed space structure on `WeightedHolomorphicSumming v F p`. -/
instance {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    NormedSpace ℂ (WeightedHolomorphicSumming v F p) where
  toModule := inferInstance
  norm_smul_le c f :=
    (isWeightedHolomorphicSumming_smul c f.isSumming).2.le

/-- Completeness of $(\Pi_p^{\mathcal{H}_v}(U, F), \pi_p^{\mathcal{H}_v})$ when $F$ is a
complex Banach space. -/
instance {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    CompleteSpace (WeightedHolomorphicSumming v F p) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu_base : CauchySeq (fun n ↦ (u n).toWeightedHolomorphic) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    simp only [dist_eq_norm] at hN ⊢
    exact (u m - u k).norm_toWeightedHolomorphic_le.trans_lt (hN m hm k hk)
  obtain ⟨f, hf_tendsto⟩ := cauchySeq_tendsto_of_complete hu_base
  have hf_sum : IsWeightedHolomorphicSumming p f := by
    rw [Metric.cauchySeq_iff] at hu
    obtain ⟨N, hN⟩ := hu 1 zero_lt_one
    have hN_bound : ∀ m ≥ N, ‖u m‖ ≤ ‖u N‖ + 1 := by
      intro m hm
      have hdist : ‖u m - u N‖ < 1 := by simpa [dist_eq_norm] using hN m hm N le_rfl
      calc ‖u m‖ = ‖(u m - u N) + u N‖ := by rw [sub_add_cancel]
        _ ≤ ‖u m - u N‖ + ‖u N‖ := norm_add_le _ _
        _ ≤ 1 + ‖u N‖ := by gcongr
        _ = ‖u N‖ + 1 := add_comm _ _
    refine ⟨‖u N‖ + 1, add_nonneg (_root_.norm_nonneg _) zero_le_one, fun n lam x ↦ ?_⟩
    have htend_eval : Tendsto (fun m ↦
        ‖WithLp.toLp p
          (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • (u m).toWeightedHolomorphic (x i))‖)
        atTop (𝓝 ‖WithLp.toLp p (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • f (x i))‖) := by
      refine Tendsto.norm (Tendsto.comp (PiLp.continuous_toLp p _).continuousAt
        (tendsto_pi_nhds.2 fun i ↦ ?_))
      have hpt : Tendsto (fun m ↦ (u m).toWeightedHolomorphic (x i)) atTop (𝓝 (f (x i))) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ _root_.norm_nonneg _) (fun m ↦ ?_)
          (by simpa only [mul_zero] using
            (tendsto_iff_norm_sub_tendsto_zero.1 hf_tendsto).const_mul (v (x i))⁻¹)
        have hvpos := v.pos (x i)
        calc ‖(u m).toWeightedHolomorphic (x i) - f (x i)‖
            = (v (x i))⁻¹ * (v (x i) * ‖((u m).toWeightedHolomorphic - f) (x i)‖) := by
              field_simp [hvpos.ne']; rfl
          _ ≤ (v (x i))⁻¹ * ‖(u m).toWeightedHolomorphic - f‖ :=
              mul_le_mul_of_nonneg_left (((u m).toWeightedHolomorphic - f).weighted_norm_apply_le _)
                (inv_nonneg.2 hvpos.le)
      exact hpt.const_smul _
    refine le_of_tendsto htend_eval ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    calc ‖WithLp.toLp p (fun i : Fin n ↦
            (lam i * (v (x i) : ℂ)) • (u m).toWeightedHolomorphic (x i))‖
        ≤ ‖u m‖ * weightedWeakSup v p lam x :=
          norm_toLp_le_weightedHolomorphicSummingNorm (u m).isSumming lam x
      _ ≤ (‖u N‖ + 1) * weightedWeakSup v p lam x :=
          mul_le_mul_of_nonneg_right (hN_bound m hm) (weightedWeakSup_nonneg v p lam x)
  refine ⟨⟨f, hf_sum⟩, ?_⟩
  rw [Metric.cauchySeq_iff] at hu
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [dist_eq_norm]
  have hle : ‖u k - ⟨f, hf_sum⟩‖ ≤ ε / 2 := by
    change weightedHolomorphicSummingNorm p ((u k).toWeightedHolomorphic - f) ≤ ε / 2
    refine weightedHolomorphicSummingNorm_le p (half_pos hε).le fun n lam x ↦ ?_
    have htend_eval : Tendsto (fun m ↦
        ‖WithLp.toLp p (fun i : Fin n ↦
          (lam i * (v (x i) : ℂ)) •
            ((u k).toWeightedHolomorphic - (u m).toWeightedHolomorphic) (x i))‖)
        atTop (𝓝 ‖WithLp.toLp p (fun i : Fin n ↦
          (lam i * (v (x i) : ℂ)) • ((u k).toWeightedHolomorphic - f) (x i))‖) := by
      refine Tendsto.norm (Tendsto.comp (PiLp.continuous_toLp p _).continuousAt
        (tendsto_pi_nhds.2 fun i ↦ ?_))
      have hpt : Tendsto (fun m ↦ (u m).toWeightedHolomorphic (x i)) atTop (𝓝 (f (x i))) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ _root_.norm_nonneg _) (fun m ↦ ?_)
          (by simpa only [mul_zero] using
            (tendsto_iff_norm_sub_tendsto_zero.1 hf_tendsto).const_mul (v (x i))⁻¹)
        have hvpos := v.pos (x i)
        calc ‖(u m).toWeightedHolomorphic (x i) - f (x i)‖
            = (v (x i))⁻¹ * (v (x i) * ‖((u m).toWeightedHolomorphic - f) (x i)‖) := by
              field_simp [hvpos.ne']; rfl
          _ ≤ (v (x i))⁻¹ * ‖(u m).toWeightedHolomorphic - f‖ :=
              mul_le_mul_of_nonneg_left (((u m).toWeightedHolomorphic - f).weighted_norm_apply_le _)
                (inv_nonneg.2 hvpos.le)
      exact (tendsto_const_nhds.sub hpt).const_smul _
    refine le_of_tendsto htend_eval ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    have hkm : ‖u k - u m‖ ≤ ε / 2 := by
      simpa [dist_eq_norm] using (hN k hk m hm).le
    calc ‖WithLp.toLp p (fun i : Fin n ↦
            (lam i * (v (x i) : ℂ)) •
              ((u k).toWeightedHolomorphic - (u m).toWeightedHolomorphic) (x i))‖
        ≤ ‖u k - u m‖ * weightedWeakSup v p lam x :=
          norm_toLp_le_weightedHolomorphicSummingNorm (u k - u m).isSumming lam x
      _ ≤ (ε / 2) * weightedWeakSup v p lam x :=
          mul_le_mul_of_nonneg_right hkm (weightedWeakSup_nonneg v p lam x)
  exact hle.trans_lt (half_lt_self hε)

end BanachIdealSpace

section WeightRestriction

variable {E : Type*} [TopologicalSpace E]

/-- Restriction of a weight $v$ on $U$ to an open subset $V \subseteq U$. -/
def restrictWeight {V U : Opens E} (hVU : V ≤ U) (v : HolomorphicWeight U) :
    HolomorphicWeight V where
  toFun x := v ⟨x.1, hVU x.2⟩
  continuous_toFun := v.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)
  pos' x := v.pos ⟨x.1, hVU x.2⟩

@[simp]
theorem restrictWeight_apply {V U : Opens E} (hVU : V ≤ U) (v : HolomorphicWeight U) (x : V) :
    restrictWeight hVU v x = v ⟨x.1, hVU x.2⟩ := by
  simp [restrictWeight]

end WeightRestriction

section BanachIdealOperators

variable {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Rank-one $p$-summing norm identity: for any $h \in \mathcal{H}_v(U)$ and
$y \in F$, $h \cdot y \in \Pi_p^{\mathcal{H}_v}(U, F)$ with
$\pi_p^{\mathcal{H}_v}(h \cdot y) = \|h\|_v \|y\|$. -/
theorem isWeightedHolomorphicSumming_smulLeft {U : Opens E} {v : HolomorphicWeight U}
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (h : WeightedHolomorphic v ℂ) (y : F) :
    IsWeightedHolomorphicSumming p (smulLeft h y) ∧
      weightedHolomorphicSummingNorm p (smulLeft h y) = ‖h‖ * ‖y‖ := by
  have hbound : ∀ (n : ℕ) (lam : Fin n → ℂ) (x : Fin n → U),
      ‖WithLp.toLp p (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • smulLeft h y (x i))‖ ≤
        (‖h‖ * ‖y‖) * weightedWeakSup v p lam x := by
    intro n lam x
    by_cases hh : ‖h‖ = 0
    · have hh0 : h = 0 := norm_eq_zero.1 hh
      have hs0 :
          WithLp.toLp p (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • smulLeft h y (x i)) = 0 := by
        ext i; simp [hh0]
      rw [hs0, norm_zero, hh, zero_mul, zero_mul]
    · have hh_pos : 0 < ‖h‖ := lt_of_le_of_ne h.norm_nonneg (Ne.symm hh)
      let g₀ : WeightedHolomorphic v ℂ := ((‖h‖ : ℂ)⁻¹) • h
      have hg₀_norm : ‖g₀‖ ≤ 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hh_pos.le,
          inv_mul_cancel₀ hh_pos.ne']
      have hcoord : ∀ i : Fin n,
          ‖(lam i * (v (x i) : ℂ)) • smulLeft h y (x i)‖ ≤
            (‖h‖ * ‖y‖) * ‖(lam i * (v (x i) : ℂ)) • g₀ (x i)‖ := by
        intro i
        simp only [g₀, smulLeft_apply, WeightedHolomorphic.smul_apply, smul_eq_mul, norm_smul,
          norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hh_pos.le]
        field_simp [hh_pos.ne']
        exact le_rfl
      have hmono :
          ‖WithLp.toLp p (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • smulLeft h y (x i))‖ ≤
            ‖WithLp.toLp p (fun i : Fin n ↦
              (‖h‖ * ‖y‖) • ((lam i * (v (x i) : ℂ)) • g₀ (x i)))‖ := by
        refine PiLp.norm_mono fun i ↦ ?_
        rw [PiLp.toLp_apply, PiLp.toLp_apply]
        have hpos_c : 0 ≤ ‖h‖ * ‖y‖ := mul_nonneg h.norm_nonneg (_root_.norm_nonneg y)
        calc ‖(lam i * (v (x i) : ℂ)) • smulLeft h y (x i)‖
            ≤ (‖h‖ * ‖y‖) * ‖(lam i * (v (x i) : ℂ)) • g₀ (x i)‖ := hcoord i
          _ = ‖(‖h‖ * ‖y‖) • ((lam i * (v (x i) : ℂ)) • g₀ (x i))‖ := by
              symm
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos_c]
      have hsmul :
          ‖WithLp.toLp p (fun i : Fin n ↦
            (‖h‖ * ‖y‖) • ((lam i * (v (x i) : ℂ)) • g₀ (x i)))‖ =
            (‖h‖ * ‖y‖) *
              ‖WithLp.toLp p (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • g₀ (x i))‖ := by
        have heq : (WithLp.toLp p (fun i : Fin n ↦
            (‖h‖ * ‖y‖) • ((lam i * (v (x i) : ℂ)) • g₀ (x i)))) =
            (‖h‖ * ‖y‖) • WithLp.toLp p (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • g₀ (x i)) :=
          rfl
        rw [heq, norm_smul, Real.norm_of_nonneg (mul_nonneg h.norm_nonneg (_root_.norm_nonneg y))]
      exact hmono.trans (hsmul.le.trans (mul_le_mul_of_nonneg_left
        (le_weightedWeakSup v p lam x hg₀_norm) (mul_nonneg h.norm_nonneg (_root_.norm_nonneg y))))
  have hs : IsWeightedHolomorphicSumming p (smulLeft h y) :=
    ⟨‖h‖ * ‖y‖, mul_nonneg h.norm_nonneg (_root_.norm_nonneg y), hbound⟩
  refine ⟨hs, le_antisymm
    (weightedHolomorphicSummingNorm_le p
      (mul_nonneg h.norm_nonneg (_root_.norm_nonneg y)) hbound) ?_⟩
  rw [← norm_smulLeft h y]
  exact norm_le_weightedHolomorphicSummingNorm hs

@[simp]
theorem weightedHolomorphicSummingNorm_smulLeft {U : Opens E} {v : HolomorphicWeight U}
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (h : WeightedHolomorphic v ℂ) (y : F) :
    weightedHolomorphicSummingNorm p (smulLeft h y) = ‖h‖ * ‖y‖ :=
  (isWeightedHolomorphicSumming_smulLeft p h y).2

/-- Banach ideal property of $[\Pi_p^{\mathcal{H}_v}, \pi_p^{\mathcal{H}_v}]$ under
postcomposition and holomorphic pullback. -/
theorem isWeightedHolomorphicSumming_ideal {V : Opens H} {U : Opens E} (w : HolomorphicWeight V)
    (v : HolomorphicWeight U) (h : H → E) (hh : DifferentiableOn ℂ h V)
    (hUV : Set.MapsTo h V U) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ x : V, w x / v ⟨h x.1, hUV x.2⟩ ≤ C)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : WeightedHolomorphic v F}
    (hf : IsWeightedHolomorphicSumming p f) (T : F →L[ℂ] G) :
    IsWeightedHolomorphicSumming p
        (postcomp T (compHolomorphic w v h hh hUV C hC0 hC f)) ∧
      weightedHolomorphicSummingNorm p
          (postcomp T (compHolomorphic w v h hh hUV C hC0 hC f)) ≤
        ‖T‖ * weightedHolomorphicSummingNorm p f * C := by
  let compOp := compHolomorphic (F := F) w v h hh hUV C hC0 hC
  let target := postcomp T (compOp f)
  have hK : 0 ≤ ‖T‖ * weightedHolomorphicSummingNorm p f * C :=
    mul_nonneg (mul_nonneg (_root_.norm_nonneg T) (weightedHolomorphicSummingNorm_nonneg p f)) hC0
  have hbound : ∀ (n : ℕ) (lam : Fin n → ℂ) (x : Fin n → V),
      ‖WithLp.toLp p (fun i : Fin n ↦ (lam i * (w (x i) : ℂ)) • target (x i))‖ ≤
        (‖T‖ * weightedHolomorphicSummingNorm p f * C) * weightedWeakSup w p lam x := by
    intro n lam x
    rcases eq_or_ne n 0 with rfl | hn
    · have h0 : WithLp.toLp p (fun i : Fin 0 ↦ (lam i * (w (x i) : ℂ)) • target (x i)) = 0 := by
        ext i; exact Fin.elim0 i
      rw [h0, norm_zero]
      exact mul_nonneg hK (weightedWeakSup_nonneg w p lam x)
    · let y : Fin n → U := fun i ↦ ⟨h (x i).1, hUV (x i).2⟩
      let mu : Fin n → ℂ := fun i ↦ lam i * ((w (x i) / v (y i) : ℝ) : ℂ)
      have hmu_v : ∀ i : Fin n, mu i * (v (y i) : ℂ) = lam i * (w (x i) : ℂ) := by
        intro i
        have hvne : (v (y i) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (v.ne_zero (y i))
        simp only [mu, Complex.ofReal_div]
        field_simp [hvne]
      have hLHS_mono :
          ‖WithLp.toLp p (fun i : Fin n ↦ (lam i * (w (x i) : ℂ)) • target (x i))‖ ≤
            ‖WithLp.toLp p (fun i : Fin n ↦
              ‖T‖ • ((mu i * (v (y i) : ℂ)) • f (y i)))‖ := by
        refine PiLp.norm_mono fun i ↦ ?_
        rw [PiLp.toLp_apply, PiLp.toLp_apply]
        have hpos_T : 0 ≤ ‖T‖ := _root_.norm_nonneg T
        calc ‖(lam i * (w (x i) : ℂ)) • target (x i)‖
            = ‖lam i * (w (x i) : ℂ)‖ * ‖T (f (y i))‖ := by
                simp only [target, compOp, postcomp_apply, compHolomorphic_apply, norm_smul]
                rfl
          _ ≤ ‖lam i * (w (x i) : ℂ)‖ * (‖T‖ * ‖f (y i)‖) :=
                mul_le_mul_of_nonneg_left (T.le_opNorm _) (_root_.norm_nonneg _)
          _ = ‖T‖ * (‖lam i * (w (x i) : ℂ)‖ * ‖f (y i)‖) := by ring
          _ = ‖‖T‖ • ((mu i * (v (y i) : ℂ)) • f (y i))‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg hpos_T, hmu_v i]
      have hLHS_smul :
          ‖WithLp.toLp p (fun i : Fin n ↦ ‖T‖ • ((mu i * (v (y i) : ℂ)) • f (y i)))‖ =
            ‖T‖ * ‖WithLp.toLp p (fun i : Fin n ↦ (mu i * (v (y i) : ℂ)) • f (y i))‖ := by
        have heq : (WithLp.toLp p (fun i : Fin n ↦ ‖T‖ • ((mu i * (v (y i) : ℂ)) • f (y i)))) =
            ‖T‖ • WithLp.toLp p (fun i : Fin n ↦ (mu i * (v (y i) : ℂ)) • f (y i)) := rfl
        rw [heq, norm_smul, Real.norm_of_nonneg (_root_.norm_nonneg T)]
      have hC_pos : 0 < C := by
        have h0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
        exact lt_of_lt_of_le (div_pos (w.pos (x h0)) (v.pos (y h0))) (hC (x h0))
      have hweak_le : weightedWeakSup v p mu y ≤ C * weightedWeakSup w p lam x := by
        have hnonempty : Nonempty (Metric.closedBall (0 : WeightedHolomorphic v ℂ) 1) :=
          ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
        refine ciSup_le fun g ↦ ?_
        let g₀ : WeightedHolomorphic w ℂ :=
          ((C : ℂ)⁻¹) • compHolomorphic w v h hh hUV C hC0 hC g.1
        have hg₀_norm : ‖g₀‖ ≤ 1 := by
          rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hC_pos.le]
          calc C⁻¹ * ‖compHolomorphic (F := ℂ) w v h hh hUV C hC0 hC g.1‖
              ≤ C⁻¹ * (C * ‖g.1‖) :=
                mul_le_mul_of_nonneg_left
                  (((compHolomorphic (F := ℂ) w v h hh hUV C hC0 hC).le_opNorm g.1).trans
                    (mul_le_mul_of_nonneg_right (norm_compHolomorphic_le w v h hh hUV C hC0 hC)
                      g.1.norm_nonneg)) (inv_nonneg.2 hC_pos.le)
            _ ≤ C⁻¹ * (C * 1) := by
                gcongr
                exact mem_closedBall_zero_iff.1 g.2
            _ = 1 := by field_simp [hC_pos.ne']
        have heq_g : WithLp.toLp p (fun i : Fin n ↦ (mu i * (v (y i) : ℂ)) • g.1 (y i)) =
            (C : ℂ) • WithLp.toLp p (fun i : Fin n ↦ (lam i * (w (x i) : ℂ)) • g₀ (x i)) := by
          ext i
          rw [PiLp.toLp_apply, PiLp.smul_apply, PiLp.toLp_apply]
          simp only [g₀, WeightedHolomorphic.smul_apply, compHolomorphic_apply, smul_eq_mul,
            hmu_v i]
          change lam i * (w (x i) : ℂ) * g.1 (y i) =
            (C : ℂ) * (lam i * (w (x i) : ℂ) * ((C : ℂ)⁻¹ * g.1 (y i)))
          have hCne : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC_pos.ne'
          field_simp [hCne]
        rw [heq_g, norm_smul, Complex.norm_real, Real.norm_of_nonneg hC_pos.le]
        exact mul_le_mul_of_nonneg_left (le_weightedWeakSup w p lam x hg₀_norm) hC_pos.le
      calc ‖WithLp.toLp p (fun i : Fin n ↦ (lam i * (w (x i) : ℂ)) • target (x i))‖
          ≤ ‖T‖ * ‖WithLp.toLp p (fun i : Fin n ↦ (mu i * (v (y i) : ℂ)) • f (y i))‖ :=
            hLHS_mono.trans hLHS_smul.le
        _ ≤ ‖T‖ * (weightedHolomorphicSummingNorm p f * weightedWeakSup v p mu y) :=
            mul_le_mul_of_nonneg_left (norm_toLp_le_weightedHolomorphicSummingNorm hf mu y)
              (_root_.norm_nonneg T)
        _ ≤ ‖T‖ * (weightedHolomorphicSummingNorm p f * (C * weightedWeakSup w p lam x)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hweak_le (weightedHolomorphicSummingNorm_nonneg p f))
              (_root_.norm_nonneg T)
        _ = (‖T‖ * weightedHolomorphicSummingNorm p f * C) * weightedWeakSup w p lam x := by ring
  exact ⟨⟨_, hK, hbound⟩, weightedHolomorphicSummingNorm_le p hK hbound⟩

/-- Ideal norm bound
$\pi_p^{\mathcal{H}_w}(T \circ f \circ h) \le \|T\| \pi_p^{\mathcal{H}_v}(f) C$. -/
theorem weightedHolomorphicSummingNorm_ideal_le {V : Opens H} {U : Opens E}
    (w : HolomorphicWeight V) (v : HolomorphicWeight U) (h : H → E) (hh : DifferentiableOn ℂ h V)
    (hUV : Set.MapsTo h V U) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ x : V, w x / v ⟨h x.1, hUV x.2⟩ ≤ C)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : WeightedHolomorphic v F}
    (hf : IsWeightedHolomorphicSumming p f) (T : F →L[ℂ] G) :
    weightedHolomorphicSummingNorm p
        (postcomp T (compHolomorphic w v h hh hUV C hC0 hC f)) ≤
      ‖T‖ * weightedHolomorphicSummingNorm p f * C :=
  (isWeightedHolomorphicSumming_ideal w v h hh hUV C hC0 hC hf T).2

/-- Subset specialization of the ideal property: if $V \subseteq U$ are open subsets of $E$,
$h \in \mathcal{H}(V, U)$ satisfies $c_v(h) := \sup_{x \in V} v(x) / v(h(x)) < \infty$,
$f \in \Pi_p^{\mathcal{H}_v}(U, F)$, and $T \in \mathcal{L}(F, G)$, then
$T \circ f \circ h \in \Pi_p^{\mathcal{H}_v}(V, G)$ with
$\pi_p^{\mathcal{H}_v}(T \circ f \circ h) \le \|T\| \pi_p^{\mathcal{H}_v}(f) c_v(h)$. -/
theorem isWeightedHolomorphicSumming_ideal_subset {V U : Opens E} (hVU : V ≤ U)
    (v : HolomorphicWeight U) (h : E → E) (hh : DifferentiableOn ℂ h V)
    (hUV : Set.MapsTo h V U)
    (hbdd : BddAbove (Set.range fun x : V ↦ v ⟨x.1, hVU x.2⟩ / v ⟨h x.1, hUV x.2⟩))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : WeightedHolomorphic v F}
    (hf : IsWeightedHolomorphicSumming p f) (T : F →L[ℂ] G) :
    let cv : ℝ := ⨆ x : V, v ⟨x.1, hVU x.2⟩ / v ⟨h x.1, hUV x.2⟩
    let hcv0 : 0 ≤ cv := Real.iSup_nonneg fun x ↦
      div_nonneg (v.pos ⟨x.1, hVU x.2⟩).le (v.pos ⟨h x.1, hUV x.2⟩).le
    let hcv : ∀ x : V, restrictWeight hVU v x / v ⟨h x.1, hUV x.2⟩ ≤ cv :=
      fun x ↦ by rw [restrictWeight_apply]; exact le_ciSup hbdd x
    IsWeightedHolomorphicSumming p
        (postcomp T (compHolomorphic (restrictWeight hVU v) v h hh hUV cv hcv0 hcv f)) ∧
      weightedHolomorphicSummingNorm p
          (postcomp T (compHolomorphic (restrictWeight hVU v) v h hh hUV cv hcv0 hcv f)) ≤
        ‖T‖ * weightedHolomorphicSummingNorm p f * cv := by
  intro cv hcv0 hcv
  exact isWeightedHolomorphicSumming_ideal (restrictWeight hVU v) v h hh hUV cv hcv0 hcv hf T

/-- Injectivity of $[\Pi_p^{\mathcal{H}_v}, \pi_p^{\mathcal{H}_v}]$: if $\iota : F \to G$ is a
linear isometry and $\iota \circ f \in \Pi_p^{\mathcal{H}_v}(U, G)$, then
$f \in \Pi_p^{\mathcal{H}_v}(U, F)$ with
$\pi_p^{\mathcal{H}_v}(f) = \pi_p^{\mathcal{H}_v}(\iota \circ f)$. -/
theorem isWeightedHolomorphicSumming_of_isometry_comp {U : Opens E} {v : HolomorphicWeight U}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : WeightedHolomorphic v F} {ι : F →L[ℂ] G}
    (hι : ∀ y : F, ‖ι y‖ = ‖y‖) (hιf : IsWeightedHolomorphicSumming p (postcomp ι f)) :
    IsWeightedHolomorphicSumming p f ∧
      weightedHolomorphicSummingNorm p f = weightedHolomorphicSummingNorm p (postcomp ι f) := by
  have hnorm_eq : ∀ (n : ℕ) (lam : Fin n → ℂ) (x : Fin n → U),
      ‖WithLp.toLp p (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • f (x i))‖ =
        ‖WithLp.toLp p (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • (postcomp ι f) (x i))‖ := by
    intro n lam x
    refine le_antisymm (PiLp.norm_mono fun i ↦ ?_) (PiLp.norm_mono fun i ↦ ?_)
    · rw [PiLp.toLp_apply, PiLp.toLp_apply, postcomp_apply, norm_smul, norm_smul, hι]
    · rw [PiLp.toLp_apply, PiLp.toLp_apply, postcomp_apply, norm_smul, norm_smul, hι]
  have hs : IsWeightedHolomorphicSumming p f := by
    obtain ⟨C, hC0, hC⟩ := hιf
    exact ⟨C, hC0, fun n lam x ↦ (hnorm_eq n lam x).le.trans (hC n lam x)⟩
  refine ⟨hs, le_antisymm ?_ ?_⟩
  · refine weightedHolomorphicSummingNorm_le p
      (weightedHolomorphicSummingNorm_nonneg p (postcomp ι f)) fun n lam x ↦ ?_
    rw [hnorm_eq n lam x]
    exact norm_toLp_le_weightedHolomorphicSummingNorm hιf lam x
  · refine weightedHolomorphicSummingNorm_le p
      (weightedHolomorphicSummingNorm_nonneg p f) fun n lam x ↦ ?_
    rw [← hnorm_eq n lam x]
    exact norm_toLp_le_weightedHolomorphicSummingNorm hs lam x

/-- Equality $\pi_p^{\mathcal{H}_v}(f) = \pi_p^{\mathcal{H}_v}(\iota \circ f)$ under
postcomposition by a linear isometry $\iota$. -/
theorem weightedHolomorphicSummingNorm_of_isometry_comp {U : Opens E} {v : HolomorphicWeight U}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : WeightedHolomorphic v F} {ι : F →L[ℂ] G}
    (hι : ∀ y : F, ‖ι y‖ = ‖y‖) (hιf : IsWeightedHolomorphicSumming p (postcomp ι f)) :
    weightedHolomorphicSummingNorm p f = weightedHolomorphicSummingNorm p (postcomp ι f) :=
  (isWeightedHolomorphicSumming_of_isometry_comp hι hιf).2

end BanachIdealOperators

end Papers.arxiv_2501_15863

end
