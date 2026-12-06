module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Khandani, "Interpolative Metrics Are
   Not New: A Study of Generalized Contractions in b-Suprametric Spaces", arXiv:2506.11205,
   https://arxiv.org/abs/2506.11205v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.SuprametricSpace.Contraction
public import Papers.arxiv_2506_11205.Examples

import Papers.arxiv_2506_11205.MainTheorem
import Papers.arxiv_2506_11205.Preliminaries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-!
# Corollaries for Strong $b$-Suprametrics, Suprametrics, $b$-Metrics, and Interpolative Metrics

This module formalizes all corollaries and literature deductions from Hassan Khandani,
*Interpolative Metrics Are Not New: A Study of Generalized Contractions in $b$-Suprametric Spaces*
(`arXiv:2506.11205v1`), Section 1.1 & Section 2 (`manuscript.tex` lines 238--248 and 476--516):

1. **Corollary 1**: Ćirić–Matkowski fixed-point theorem on
   complete strong $b$-suprametric spaces and complete suprametric spaces without extra continuity
   hypotheses (`corollary1_strong_bsuprametric`, `corollary1_suprametric`, and
   `corollary1_strong_bsupra_or_suprametric`).
2. **Corollary 2 (Berzig, 2024, Theorem 3.2 and Theorem 2.1)**: specialization of Theorem 3 to
   Matkowski contractions $\Delta(Tx, Ty) \le \theta(\Delta(x, y))$ with bounded orbits on
   complete $b$-suprametric and strong $b$-suprametric spaces (`corollary2_berzig_thm3_2` and
   `corollary2_berzig_thm2_1`).
3. **Corollary 3**: Ćirić–Matkowski fixed-point theorem on complete
   $b$-metric spaces (`corollary3_cirictype_bmetric`).
4. **Corollary 4 and Theorem 2 (Karapinar et al., 2025, Theorem 2.2)**:
   Ćirić–Matkowski fixed-point theorem on complete $(\alpha, c)$-interpolative metric spaces
   (`corollary4_gen_interpolative`, `corollary4_nonneg_interpolative`), together with automatic
   Cauchyness and orbit boundedness of Picard iterates
   (`isCauchySeq_iterate_of_isNonnegInterpolativeMetric`,
   `hasBoundedOrbits_of_isNonnegInterpolativeMetric`) yielding the unconditional Theorem 2
   (`theorem2_karapinar`).
5. **Czerwik (1993) and Kajántó–Lukács (2018) $b$-metric Matkowski theorem**: unconditional
   deduction from Corollary 3 (`corollary_czerwik_kajanto_bmetric`), deriving orbit boundedness
   directly from the Matkowski contraction condition.
6. **Separating non-vacuity witnesses**:
   - `corollary1_nonvacuous_on_jleliSametSuprametric`: a genuinely non-constant piecewise
     Ćirić–Matkowski contraction on `jleliSametSuprametric` that fails to be a Matkowski
     contraction for any comparison function, witnessing Theorem 3 and Corollary 1 on a complete
     non-$b$-metric suprametric space.
   - `theorem3_nonvacuous_on_expSuprametric`: non-constant infinite-orbit contraction
     $T(x) = x / 2$ on the non-discrete complete non-$b$-metric suprametric space
     `BMetric.expSuprametric`.
   - `theorem2_nonvacuous_on_sqDist`: unconditional witness of `theorem2_karapinar` on
     $(\mathbb{R}, \mathrm{sqDist})$ with $\alpha = 1/2$, $c = 2$, $\theta(t) = t / 4$, and
     $T(x) = x / 2$.

## Main declarations

- `Papers.arxiv_2506_11205.corollary1_strong_bsuprametric`,
  `Papers.arxiv_2506_11205.corollary1_suprametric`,
  `Papers.arxiv_2506_11205.corollary1_strong_bsupra_or_suprametric`.
- `Papers.arxiv_2506_11205.corollary2_berzig_thm3_2`,
  `Papers.arxiv_2506_11205.corollary2_berzig_thm2_1`.
- `Papers.arxiv_2506_11205.corollary3_cirictype_bmetric`.
- `Papers.arxiv_2506_11205.corollary4_gen_interpolative`,
  `Papers.arxiv_2506_11205.corollary4_nonneg_interpolative`,
  `Papers.arxiv_2506_11205.isCauchySeq_iterate_of_isNonnegInterpolativeMetric`,
  `Papers.arxiv_2506_11205.hasBoundedOrbits_of_isNonnegInterpolativeMetric`,
  `Papers.arxiv_2506_11205.theorem2_karapinar`.
- `Papers.arxiv_2506_11205.corollary_czerwik_kajanto_bmetric`.
- `Papers.arxiv_2506_11205.corollary1_nonvacuous_on_jleliSametSuprametric`,
  `Papers.arxiv_2506_11205.theorem3_nonvacuous_on_expSuprametric`,
  `Papers.arxiv_2506_11205.theorem2_nonvacuous_on_sqDist`.

## Source correspondence

- `manuscript.tex` (`arXiv:2506.11205v1`), Section 1.1 & Section 2:
  - Theorem 2 (Karapinar et al., 2025, Theorem 2.2, lines 238--248):
    `isCauchySeq_iterate_of_isNonnegInterpolativeMetric`,
    `hasBoundedOrbits_of_isNonnegInterpolativeMetric`, `theorem2_karapinar`.
  - Corollary 1 (lines 476--484):
    `corollary1_strong_bsuprametric`, `corollary1_suprametric`,
    `corollary1_strong_bsupra_or_suprametric`.
  - Corollary 2 (Berzig, 2024, Theorem 3.2 & Theorem 2.1, lines 486--495):
    `corollary2_berzig_thm3_2`, `corollary2_berzig_thm2_1`.
  - Corollary 3 (lines 497--503): `corollary3_cirictype_bmetric`.
  - Corollary 4 (lines 507--515): `corollary4_gen_interpolative`,
    `corollary4_nonneg_interpolative`.
  - Czerwik (1993) / Kajántó–Lukács (2018) deduction (line 516):
    `corollary_czerwik_kajanto_bmetric`.
  - Non-vacuity and separation witnesses: `corollary1_nonvacuous_on_jleliSametSuprametric`,
    `theorem3_nonvacuous_on_expSuprametric`, `theorem2_nonvacuous_on_sqDist`.
-/

public section

namespace Papers.arxiv_2506_11205

open Filter BMetric PaperLib.BMetric
open scoped Topology

/-! ### Corollary 1: Strong $b$-Suprametric and Suprametric Spaces -/

section Corollary1

variable {X : Type*} {s c : ℝ} {Δ : X → X → ℝ} {θ : ℝ → ℝ} {T : X → X}

/-- **Corollary 1 (strong $b$-suprametric case)**: on a nonempty
complete strong $b$-suprametric space $(X, \Delta)$, automatic joint (and hence separate)
sequential continuity of $\Delta$ removes the continuity hypothesis in Theorem 3. -/
theorem corollary1_strong_bsuprametric [Nonempty X] (hΔ : IsStrongBSuprametric s c Δ)
    (hc : IsComplete Δ) (hθ : IsComparisonFunction θ)
    (hcontr : ∀ x y : X, Δ (T x) (T y) ≤ θ (max (Δ x y) (max (Δ x (T x)) (Δ y (T y)))))
    (horb : HasBoundedOrbits Δ T) :
    (∃! ξ : X, Function.IsFixedPt T ξ) ∧
      ∀ (ξ : X), Function.IsFixedPt T ξ →
        ∀ x : X, ConvergesTo Δ (fun n : ℕ ↦ (T^[n]) x) ξ :=
  theorem3_bsupra_gen_matko hΔ.isBSuprametric hc hθ hcontr
    (Or.inr hΔ.isSeqSeparatelyContinuous) horb

/-- **Corollary 1 (suprametric case)**: on a nonempty complete
suprametric space $(X, \Delta)$, automatic joint (and hence separate) sequential continuity of
$\Delta$ removes the continuity hypothesis in Theorem 3. -/
theorem corollary1_suprametric [Nonempty X] (hΔ : IsSuprametric c Δ) (hc : IsComplete Δ)
    (hθ : IsComparisonFunction θ)
    (hcontr : ∀ x y : X, Δ (T x) (T y) ≤ θ (max (Δ x y) (max (Δ x (T x)) (Δ y (T y)))))
    (horb : HasBoundedOrbits Δ T) :
    (∃! ξ : X, Function.IsFixedPt T ξ) ∧
      ∀ (ξ : X), Function.IsFixedPt T ξ →
        ∀ x : X, ConvergesTo Δ (fun n : ℕ ↦ (T^[n]) x) ξ :=
  theorem3_bsupra_gen_matko hΔ.isBSuprametric_one hc hθ hcontr
    (Or.inr hΔ.isSeqSeparatelyContinuous) horb

/-- **Corollary 1 (combined statement)**: let $(X, \Delta)$ be
a nonempty complete strong $b$-suprametric space or a nonempty complete suprametric space,
$\theta \in \Theta_1$, and $T : X \to X$ a Ćirić–Matkowski contraction with bounded orbits. Then
$T$ has a unique fixed point $\xi$, and $\{T^n x\}$ converges to $\xi$ for every $x \in X$. -/
theorem corollary1_strong_bsupra_or_suprametric [Nonempty X]
    (hΔ : IsStrongBSuprametric s c Δ ∨ IsSuprametric c Δ) (hc : IsComplete Δ)
    (hθ : IsComparisonFunction θ)
    (hcontr : ∀ x y : X, Δ (T x) (T y) ≤ θ (max (Δ x y) (max (Δ x (T x)) (Δ y (T y)))))
    (horb : HasBoundedOrbits Δ T) :
    (∃! ξ : X, Function.IsFixedPt T ξ) ∧
      ∀ (ξ : X), Function.IsFixedPt T ξ →
        ∀ x : X, ConvergesTo Δ (fun n : ℕ ↦ (T^[n]) x) ξ := by
  rcases hΔ with hstrong | hsupra
  · exact corollary1_strong_bsuprametric hstrong hc hθ hcontr horb
  · exact corollary1_suprametric hsupra hc hθ hcontr horb

end Corollary1

/-! ### Corollary 2: Berzig (2024), Theorem 3.2 and Theorem 2.1 -/

section Corollary2

variable {X : Type*} {s c : ℝ} {Δ : X → X → ℝ} {θ : ℝ → ℝ} {T : X → X}

/-- **Corollary 2 (Berzig, 2024, Theorem 3.2)**: deduced directly from Theorem 3 on a nonempty
complete $b$-suprametric space by observing that any Matkowski contraction
$\Delta(Tx, Ty) \le \theta(\Delta(x, y))$ is $\tau_\Delta$-continuous and satisfies the
Ćirić–Matkowski contraction inequality. -/
theorem corollary2_berzig_thm3_2 [Nonempty X] (hΔ : IsBSuprametric s c Δ) (hc : IsComplete Δ)
    (hθ : IsComparisonFunction θ) (hcontr : ∀ x y : X, Δ (T x) (T y) ≤ θ (Δ x y))
    (horb : HasBoundedOrbits Δ T) :
    (∃! ξ : X, Function.IsFixedPt T ξ) ∧
      ∀ (ξ : X), Function.IsFixedPt T ξ →
        ∀ x : X, ConvergesTo Δ (fun n : ℕ ↦ (T^[n]) x) ξ := by
  have hT : IsBSuprametricMatkowskiContraction Δ θ T := ⟨hθ, hcontr⟩
  exact theorem3_bsupra_gen_matko hΔ hc hθ
    (hT.isCiricMatkowskiContraction hΔ.isSemiMetric).dist_le
    (Or.inl (hT.continuous_inducedTopology hΔ)) horb

/-- **Corollary 2 (Berzig, 2024, Theorem 2.1)**: specialization to nonempty complete strong
$b$-suprametric spaces. -/
theorem corollary2_berzig_thm2_1 [Nonempty X] (hΔ : IsStrongBSuprametric s c Δ)
    (hc : IsComplete Δ) (hθ : IsComparisonFunction θ)
    (hcontr : ∀ x y : X, Δ (T x) (T y) ≤ θ (Δ x y))
    (horb : HasBoundedOrbits Δ T) :
    (∃! ξ : X, Function.IsFixedPt T ξ) ∧
      ∀ (ξ : X), Function.IsFixedPt T ξ →
        ∀ x : X, ConvergesTo Δ (fun n : ℕ ↦ (T^[n]) x) ξ :=
  corollary2_berzig_thm3_2 hΔ.isBSuprametric hc hθ hcontr horb

end Corollary2

/-! ### Corollaries 3 and 4: $b$-Metric and Interpolative Metric Spaces -/

section Corollaries3And4

variable {X : Type*} {s α c : ℝ} {Δ : X → X → ℝ} {θ : ℝ → ℝ} {T : X → X}

/-- **Corollary 3**: Ćirić–Matkowski fixed-point theorem on a
nonempty complete $b$-metric space $(X, \Delta)$, deduced from Theorem 3 via the embedding of
$b$-metrics into $b$-suprametric spaces (`IsBMetric.isBSuprametric_zero`). -/
theorem corollary3_cirictype_bmetric [Nonempty X] (hΔ : IsBMetric s Δ) (hc : IsComplete Δ)
    (hθ : IsComparisonFunction θ)
    (hcontr : ∀ x y : X, Δ (T x) (T y) ≤ θ (max (Δ x y) (max (Δ x (T x)) (Δ y (T y)))))
    (hcont : @Continuous X X (inducedTopology Δ) (inducedTopology Δ) T ∨
      IsSeqSeparatelyContinuous Δ)
    (horb : HasBoundedOrbits Δ T) :
    (∃! ξ : X, Function.IsFixedPt T ξ) ∧
      ∀ (ξ : X), Function.IsFixedPt T ξ →
        ∀ x : X, ConvergesTo Δ (fun n : ℕ ↦ (T^[n]) x) ξ :=
  theorem3_bsupra_gen_matko (isBMetric_implies_isBSuprametric hΔ) hc hθ hcontr hcont horb

/-- **Corollary 4**: Ćirić–Matkowski fixed-point theorem on a nonempty
complete $(\alpha, c)$-interpolative metric space ($0 < \alpha < 1$, $c \ge 0$) with
$\theta \in \Theta_1$ and bounded orbits, deduced from Corollary 3 via Lemma 1.
-/
theorem corollary4_gen_interpolative [Nonempty X] (hΔ : IsInterpolativeMetric α c Δ)
    (hc : IsComplete Δ) (hθ : IsComparisonFunction θ)
    (hcontr : ∀ x y : X, Δ (T x) (T y) ≤ θ (max (Δ x y) (max (Δ x (T x)) (Δ y (T y)))))
    (horb : HasBoundedOrbits Δ T) :
    (∃! ξ : X, Function.IsFixedPt T ξ) ∧
      ∀ (ξ : X), Function.IsFixedPt T ξ →
        ∀ x : X, ConvergesTo Δ (fun n : ℕ ↦ (T^[n]) x) ξ :=
  corollary3_cirictype_bmetric hΔ.isBMetric hc hθ hcontr
    (Or.inr hΔ.isSeqSeparatelyContinuous) horb

/-- Extended $0 \le \alpha < 1$, $c \ge 0$ version of Corollary 4 for nonempty complete
nonnegative interpolative metric spaces (`IsNonnegInterpolativeMetric`). -/
theorem corollary4_nonneg_interpolative [Nonempty X] (hΔ : IsNonnegInterpolativeMetric α c Δ)
    (hc : IsComplete Δ) (hθ : IsComparisonFunction θ)
    (hcontr : ∀ x y : X, Δ (T x) (T y) ≤ θ (max (Δ x y) (max (Δ x (T x)) (Δ y (T y)))))
    (horb : HasBoundedOrbits Δ T) :
    (∃! ξ : X, Function.IsFixedPt T ξ) ∧
      ∀ (ξ : X), Function.IsFixedPt T ξ →
        ∀ x : X, ConvergesTo Δ (fun n : ℕ ↦ (T^[n]) x) ξ :=
  corollary3_cirictype_bmetric hΔ.isBMetric hc hθ hcontr
    (Or.inr hΔ.isSeqSeparatelyContinuous) horb

/-- **Theorem 2 (Karapinar et al., 2025, Theorem 2.2), Cauchy-iterate step**: on a nonnegative
interpolative metric space $(X, \Delta)$ ($0 \le \alpha < 1$, $c \ge 0$), every Ćirić–Matkowski
contraction has Cauchy Picard iterates $\{T^n x\}_{n=0}^\infty$ without assuming bounded orbits. -/
theorem isCauchySeq_iterate_of_isNonnegInterpolativeMetric
    (hΔ : IsNonnegInterpolativeMetric α c Δ) (hθ : IsComparisonFunction θ)
    (hcontr : ∀ x y : X, Δ (T x) (T y) ≤ θ (max (Δ x y) (max (Δ x (T x)) (Δ y (T y)))))
    (x : X) :
    IsCauchySeq Δ (fun n : ℕ ↦ (T^[n]) x) := by
  rw [isCauchySeq_iff]
  intro ε hε
  set R : ℝ := ε / 2
  have hR_pos : 0 < R := half_pos hε
  have hR_lt_ε : R < ε := half_lt_self hε
  have hθR_lt : θ R < R := hθ.apply_lt_self hR_pos
  let a : ℕ → ℝ := fun n ↦ Δ ((T^[n]) x) ((T^[n + 1]) x)
  have ha_tendsto : Tendsto a atTop (nhds 0) :=
    (tendsto_step_zero hΔ.isSemiMetric hθ hcontr x).congr
      fun n ↦ hΔ.symm ((T^[n + 1]) x) ((T^[n]) x)
  have hcontr_step : ∀ N : ℕ, (∀ k ≥ N, a k ≤ R) →
      ∀ n ≥ N, ∀ m ≥ N, Δ ((T^[n]) x) ((T^[m]) x) ≤ R →
        Δ ((T^[n + 1]) x) ((T^[m + 1]) x) ≤ θ R := by
    intro N haR n hn m hm hnm
    have han : Δ ((T^[n]) x) (T ((T^[n]) x)) ≤ R := by
      rw [← picardOrbit_succ_eq T n x]
      exact haR n hn
    have ham : Δ ((T^[m]) x) (T ((T^[m]) x)) ≤ R := by
      rw [← picardOrbit_succ_eq T m x]
      exact haR m hm
    rw [picardOrbit_succ_eq, picardOrbit_succ_eq]
    refine (hcontr ((T^[n]) x) ((T^[m]) x)).trans (hθ.monotoneOn ?_ hR_pos.le ?_)
    · exact (hΔ.nonneg _ _).trans (le_max_left _ _)
    · exact max_le hnm (max_le han ham)
  have hstep_exists : ∃ N : ℕ, (∀ k ≥ N, a k ≤ R) ∧
      ∀ n ≥ N, ∀ m ≥ N, Δ ((T^[n]) x) ((T^[m]) x) ≤ R →
        Δ ((T^[n]) x) ((T^[m + 1]) x) ≤ R := by
    rcases Metric.tendsto_atTop.mp ha_tendsto R hR_pos with ⟨N₁, hN₁⟩
    have ha_le_R : ∀ k ≥ N₁, a k ≤ R := by
      intro k hk
      have hdist := hN₁ k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hΔ.nonneg _ _)] at hdist
      exact hdist.le
    by_cases hα : α = 0
    · have hΔ0 : IsNonnegInterpolativeMetric 0 c Δ := hα ▸ hΔ
      have hstrong : IsStrongBMetric (1 + c) Δ :=
        isNonnegInterpolativeMetric_zero_iff.mp hΔ0
      have h1c_pos : 0 < 1 + c := hstrong.pos
      have hδ_pos : 0 < (R - θ R) / (1 + c) := div_pos (sub_pos.mpr hθR_lt) h1c_pos
      rcases Metric.tendsto_atTop.mp ha_tendsto ((R - θ R) / (1 + c)) hδ_pos with ⟨N₂, hN₂⟩
      refine ⟨max N₁ N₂, fun k hk ↦ ha_le_R k ((le_max_left _ _).trans hk),
        fun n hn m hm hnm ↦ ?_⟩
      have haR : ∀ k ≥ max N₁ N₂, a k ≤ R :=
        fun k hk ↦ ha_le_R k ((le_max_left _ _).trans hk)
      have hc1 : Δ ((T^[n + 1]) x) ((T^[m + 1]) x) ≤ θ R :=
        hcontr_step (max N₁ N₂) haR n hn m hm hnm
      have hdist2 := hN₂ n ((le_max_right _ _).trans hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hΔ.nonneg _ _)] at hdist2
      have hmul : (1 + c) * a n < R - θ R := (lt_div_iff₀' h1c_pos).mp hdist2
      have htri := hstrong.triangle_left ((T^[n]) x) ((T^[m + 1]) x) ((T^[n + 1]) x)
      change Δ ((T^[n]) x) ((T^[m + 1]) x) ≤
        (1 + c) * a n + Δ ((T^[n + 1]) x) ((T^[m + 1]) x) at htri
      linarith
    · let f : ℝ → ℝ := fun u ↦ u + θ R + c * (u ^ α * (θ R) ^ (1 - α))
      have hf_cont : Continuous f :=
        (continuous_id.add continuous_const).add
          (continuous_const.mul
            ((Real.continuous_rpow_const hΔ.alpha_nonneg).mul continuous_const))
      have hf0 : f 0 = θ R := by
        simp [f, Real.zero_rpow hα]
      have hgap_pos : 0 < R - f 0 := by
        rw [hf0]
        exact sub_pos.mpr hθR_lt
      rcases Metric.tendsto_atTop.mp
          (hf_cont.continuousAt.tendsto.comp ha_tendsto) (R - f 0) hgap_pos with ⟨N₂, hN₂⟩
      refine ⟨max N₁ N₂, fun k hk ↦ ha_le_R k ((le_max_left _ _).trans hk),
        fun n hn m hm hnm ↦ ?_⟩
      have haR : ∀ k ≥ max N₁ N₂, a k ≤ R :=
        fun k hk ↦ ha_le_R k ((le_max_left _ _).trans hk)
      have hc1 : Δ ((T^[n + 1]) x) ((T^[m + 1]) x) ≤ θ R :=
        hcontr_step (max N₁ N₂) haR n hn m hm hnm
      have hpow : Δ ((T^[n + 1]) x) ((T^[m + 1]) x) ^ (1 - α) ≤ (θ R) ^ (1 - α) :=
        Real.rpow_le_rpow (hΔ.nonneg _ _) hc1 hΔ.one_sub_alpha_pos.le
      have hmul : c * (a n ^ α * Δ ((T^[n + 1]) x) ((T^[m + 1]) x) ^ (1 - α)) ≤
          c * (a n ^ α * (θ R) ^ (1 - α)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (hΔ.nonneg _ _) α)) hΔ.c_nonneg
      have htri : Δ ((T^[n]) x) ((T^[m + 1]) x) ≤
          a n + Δ ((T^[n + 1]) x) ((T^[m + 1]) x) +
            c * (a n ^ α * Δ ((T^[n + 1]) x) ((T^[m + 1]) x) ^ (1 - α)) :=
        hΔ.triangle ((T^[n]) x) ((T^[m + 1]) x) ((T^[n + 1]) x)
      have hle_f : Δ ((T^[n]) x) ((T^[m + 1]) x) ≤ f (a n) := by
        change Δ ((T^[n]) x) ((T^[m + 1]) x) ≤
          a n + θ R + c * (a n ^ α * (θ R) ^ (1 - α))
        linarith
      have hdist2 := hN₂ n ((le_max_right _ _).trans hn)
      change dist (f (a n)) (f 0) < R - f 0 at hdist2
      rw [Real.dist_eq] at hdist2
      have hf_le : f (a n) ≤ R := by
        linarith [le_abs_self (f (a n) - f 0)]
      exact hle_f.trans hf_le
  obtain ⟨N, _, hstep⟩ := hstep_exists
  have hind : ∀ d : ℕ, ∀ n ≥ N, Δ ((T^[n]) x) ((T^[n + d]) x) ≤ R := by
    intro d
    induction d with
    | zero =>
      intro n _
      simpa [hΔ.self] using hR_pos.le
    | succ d ih =>
      intro n hn
      rw [← add_assoc]
      exact hstep n hn (n + d) (by omega) (ih n hn)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rcases le_total m n with hmn | hnm
  · have hsub : m + (n - m) = n := Nat.add_sub_of_le hmn
    rw [← hsub]
    exact (hind (n - m) m hm).trans_lt hR_lt_ε
  · have hsub : n + (m - n) = m := Nat.add_sub_of_le hnm
    rw [hΔ.symm, ← hsub]
    exact (hind (m - n) n hn).trans_lt hR_lt_ε

/-- **Theorem 2 (Karapinar et al., 2025, Theorem 2.2), bounded-orbits step**: every
Ćirić–Matkowski contraction on a nonnegative interpolative metric space automatically has bounded
Picard orbits. -/
theorem hasBoundedOrbits_of_isNonnegInterpolativeMetric
    (hΔ : IsNonnegInterpolativeMetric α c Δ) (hθ : IsComparisonFunction θ)
    (hcontr : ∀ x y : X, Δ (T x) (T y) ≤ θ (max (Δ x y) (max (Δ x (T x)) (Δ y (T y))))) :
    HasBoundedOrbits Δ T :=
  fun x ↦ (isBMetric_implies_isBSuprametric hΔ.isBMetric).hasBoundedOrbit_of_isCauchySeq_iterate
    (isCauchySeq_iterate_of_isNonnegInterpolativeMetric hΔ hθ hcontr x)

/-- **Theorem 2 (Karapinar et al., 2025, Theorem 2.2)**: unconditional Ćirić–Matkowski
fixed-point theorem on a nonempty complete $(\alpha, c)$-interpolative metric space for
$0 \le \alpha < 1$, $c \ge 0$, and $\theta \in \Theta_2$ (`IsCComparisonFunction θ`), deduced from
Corollary 4 and automatic orbit boundedness. -/
theorem theorem2_karapinar [Nonempty X] (hΔ : IsNonnegInterpolativeMetric α c Δ)
    (hc : IsComplete Δ) (hθ : IsCComparisonFunction θ)
    (hcontr : ∀ x y : X, Δ (T x) (T y) ≤ θ (max (Δ x y) (max (Δ x (T x)) (Δ y (T y))))) :
    (∃! ξ : X, Function.IsFixedPt T ξ) ∧
      ∀ (ξ : X), Function.IsFixedPt T ξ →
        ∀ x : X, ConvergesTo Δ (fun n : ℕ ↦ (T^[n]) x) ξ :=
  corollary4_nonneg_interpolative hΔ hc hθ.isComparisonFunction hcontr
    (hasBoundedOrbits_of_isNonnegInterpolativeMetric hΔ hθ.isComparisonFunction hcontr)

/-- **Czerwik (1993) and Kajántó–Lukács (2018) $b$-metric Matkowski theorem**: unconditional
deduction from Corollary 3 for Matkowski contractions $\Delta(Tx, Ty) \le \theta(\Delta(x, y))$ on
nonempty complete $b$-metric spaces, deriving orbit boundedness directly from the contraction
condition. -/
theorem corollary_czerwik_kajanto_bmetric [Nonempty X] (hΔ : IsBMetric s Δ) (hc : IsComplete Δ)
    (hθ : IsComparisonFunction θ) (hcontr : ∀ x y : X, Δ (T x) (T y) ≤ θ (Δ x y)) :
    (∃! ξ : X, Function.IsFixedPt T ξ) ∧
      ∀ (ξ : X), Function.IsFixedPt T ξ →
        ∀ x : X, ConvergesTo Δ (fun n : ℕ ↦ (T^[n]) x) ξ := by
  have hT : IsBSuprametricMatkowskiContraction Δ θ T := ⟨hθ, hcontr⟩
  have hsup : IsBSuprametric s 0 Δ := isBMetric_implies_isBSuprametric hΔ
  have horb : HasBoundedOrbits Δ T :=
    fun x ↦ hsup.hasBoundedOrbit_of_isCauchySeq_iterate (hT.isCauchySeq_iterate hsup x)
  exact corollary3_cirictype_bmetric hΔ hc hθ
    (hT.isCiricMatkowskiContraction hsup.isSemiMetric).dist_le
    (Or.inl (hT.continuous_inducedTopology hsup)) horb

end Corollaries3And4

/-! ### Separating Non-Vacuity Witnesses -/

section NonVacuity

private lemma half_iterate_one (n : ℕ) :
    ((fun x : ℝ ↦ x / 2)^[n]) 1 = (1 : ℝ) / 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    ring

private lemma half_iterate_one_ne {m n : ℕ} (hmn : m ≠ n) :
    ((fun x : ℝ ↦ x / 2)^[m]) 1 ≠ ((fun x : ℝ ↦ x / 2)^[n]) 1 := by
  rw [half_iterate_one m, half_iterate_one n]
  intro heq
  have hpow : (2 : ℝ) ^ m = 2 ^ n := by
    have hm0 : (2 : ℝ) ^ m ≠ 0 := by positivity
    have hn0 : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [hm0, hn0] at heq
    exact heq.symm
  exact hmn ((pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective hpow)

/-- **Separating non-vacuity witness**: on $(\mathbb{R}, \mathrm{jleliSametSuprametric})$ (the
complete $1$-suprametric from Example 1 that is not a $b$-metric for any constant $s \in
\mathbb{R}$), the non-constant piecewise map $T(x) = 0$ for $|x| \le 3$ and $T(x) = 1$ for
$|x| > 3$ together with $\theta(t) = t / 2$ satisfies all hypotheses of Theorem 3 and Corollary 1
jointly while failing to be a Matkowski contraction for any comparison function $\varphi \in
\Theta_1$. -/
theorem corollary1_nonvacuous_on_jleliSametSuprametric :
    ∃ (T : ℝ → ℝ) (θ : ℝ → ℝ),
      (∃ a b : ℝ, T a ≠ T b) ∧
      (¬ ∃ φ : ℝ → ℝ, IsComparisonFunction φ ∧
        ∀ x y : ℝ, jleliSametSuprametric (T x) (T y) ≤ φ (jleliSametSuprametric x y)) ∧
      IsSuprametric 1 jleliSametSuprametric ∧
      IsComplete jleliSametSuprametric ∧
      (∀ s : ℝ, ¬ IsBMetric s jleliSametSuprametric) ∧
      IsComparisonFunction θ ∧
      (∀ x y : ℝ,
        jleliSametSuprametric (T x) (T y) ≤
          θ (max (jleliSametSuprametric x y)
            (max (jleliSametSuprametric x (T x)) (jleliSametSuprametric y (T y))))) ∧
      HasBoundedOrbits jleliSametSuprametric T ∧
      (∃! ξ : ℝ, Function.IsFixedPt T ξ) ∧
      ∀ x : ℝ, ConvergesTo jleliSametSuprametric (fun n : ℕ ↦ (T^[n]) x) 0 := by
  classical
  let T : ℝ → ℝ := fun x ↦ if |x| ≤ 3 then 0 else 1
  let θ : ℝ → ℝ := fun t ↦ (1 / 2) * t
  have hT_le : ∀ z : ℝ, |z| ≤ 3 → T z = 0 :=
    fun z hz ↦ ite_eq_left_iff.mpr (fun h ↦ False.elim (h hz))
  have hT_gt : ∀ z : ℝ, ¬ |z| ≤ 3 → T z = 1 :=
    fun z hz ↦ ite_eq_right_iff.mpr (fun h ↦ False.elim (hz h))
  have hnonconst : ∃ a b : ℝ, T a ≠ T b := by
    refine ⟨0, 4, ?_⟩
    rw [hT_le 0 (by norm_num), hT_gt 4 (by norm_num)]
    norm_num
  have hnot_matko : ¬ ∃ φ : ℝ → ℝ, IsComparisonFunction φ ∧
      ∀ x y : ℝ, jleliSametSuprametric (T x) (T y) ≤ φ (jleliSametSuprametric x y) := by
    rintro ⟨φ, hφ, hle⟩
    have hspec := hle 3 (7 / 2)
    rw [hT_le 3 (by norm_num), hT_gt (7 / 2) (by norm_num),
      jleliSametSuprametric_of_ne (by norm_num),
      jleliSametSuprametric_of_ne (by norm_num)] at hspec
    have habs01 : |(0 : ℝ) - 1| = 1 := by norm_num
    have habs3 : |(3 : ℝ) - 7 / 2| = 1 / 2 := by norm_num
    rw [habs01, habs3] at hspec
    have hlt1 : φ (Real.exp (1 / 2)) < Real.exp (1 / 2) :=
      hφ.apply_lt_self (Real.exp_pos (1 / 2))
    have hlt2 : Real.exp (1 / 2) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
    linarith
  have hθ : IsComparisonFunction θ :=
    isComparisonFunction_const_mul (by norm_num) (by norm_num)
  have hexp1 : 2 < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hexp2 : 2 * Real.exp 1 < Real.exp 2 := by
    have h2eq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have hcontr : ∀ x y : ℝ,
      jleliSametSuprametric (T x) (T y) ≤
        θ (max (jleliSametSuprametric x y)
          (max (jleliSametSuprametric x (T x)) (jleliSametSuprametric y (T y)))) := by
    intro x y
    by_cases hx : |x| ≤ 3 <;> by_cases hy : |y| ≤ 3
    · rw [hT_le x hx, hT_le y hy, jleliSametSuprametric_self]
      have hnonneg : 0 ≤ max (jleliSametSuprametric x y)
          (max (jleliSametSuprametric x 0) (jleliSametSuprametric y 0)) :=
        (jleliSametSuprametric_nonneg x y).trans (le_max_left _ _)
      dsimp [θ]
      positivity
    · rw [hT_le x hx, hT_gt y hy, jleliSametSuprametric_of_ne (by norm_num)]
      have habs01 : |(0 : ℝ) - 1| = 1 := by norm_num
      rw [habs01]
      have hy1 : 2 < |y - 1| := by
        rcases abs_cases y with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          rcases abs_cases (y - 1) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith
      have hyne : y ≠ 1 := fun h ↦ by
        rw [h, sub_self, abs_zero] at hy1
        linarith
      have hy_dist : Real.exp 2 < jleliSametSuprametric y 1 := by
        rw [jleliSametSuprametric_of_ne hyne]
        exact Real.exp_lt_exp.mpr hy1
      have hle_max : jleliSametSuprametric y 1 ≤
          max (jleliSametSuprametric x y)
            (max (jleliSametSuprametric x 0) (jleliSametSuprametric y 1)) :=
        (le_max_right _ _).trans (le_max_right _ _)
      dsimp [θ]
      linarith
    · rw [hT_gt x hx, hT_le y hy, jleliSametSuprametric_of_ne (by norm_num)]
      have habs10 : |(1 : ℝ) - 0| = 1 := by norm_num
      rw [habs10]
      have hx1 : 2 < |x - 1| := by
        rcases abs_cases x with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          rcases abs_cases (x - 1) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith
      have hxne : x ≠ 1 := fun h ↦ by
        rw [h, sub_self, abs_zero] at hx1
        linarith
      have hx_dist : Real.exp 2 < jleliSametSuprametric x 1 := by
        rw [jleliSametSuprametric_of_ne hxne]
        exact Real.exp_lt_exp.mpr hx1
      have hle_max : jleliSametSuprametric x 1 ≤
          max (jleliSametSuprametric x y)
            (max (jleliSametSuprametric x 1) (jleliSametSuprametric y 0)) :=
        (le_max_left _ _).trans (le_max_right _ _)
      dsimp [θ]
      linarith
    · rw [hT_gt x hx, hT_gt y hy, jleliSametSuprametric_self]
      have hnonneg : 0 ≤ max (jleliSametSuprametric x y)
          (max (jleliSametSuprametric x 1) (jleliSametSuprametric y 1)) :=
        (jleliSametSuprametric_nonneg x y).trans (le_max_left _ _)
      dsimp [θ]
      positivity
  have hT0 : T 0 = 0 := hT_le 0 (by norm_num)
  have hTT : ∀ y : ℝ, T (T y) = 0 := by
    intro y
    by_cases hy : |y| ≤ 3
    · rw [hT_le y hy, hT0]
    · rw [hT_gt y hy]
      exact hT_le 1 (by norm_num)
  have horb_mem : ∀ x : ℝ, ∀ n : ℕ, (T^[n]) x = x ∨ (T^[n]) x = 1 ∨ (T^[n]) x = 0 := by
    intro x n
    rcases n with _ | _ | k
    · exact Or.inl rfl
    · by_cases hx : |x| ≤ 3
      · exact Or.inr (Or.inr (hT_le x hx))
      · exact Or.inr (Or.inl (hT_gt x hx))
    · rw [Function.iterate_add_apply T k 2 x]
      have hk0 : ∀ m : ℕ, (T^[m]) ((T^[2]) x) = 0 := by
        intro m
        induction m with
        | zero => exact hTT x
        | succ m ihm => rw [Function.iterate_succ_apply', ihm, hT0]
      exact Or.inr (Or.inr (hk0 k))
  have horb : HasBoundedOrbits jleliSametSuprametric T := by
    intro x
    set M : ℝ :=
      max (jleliSametSuprametric x 0)
        (max (jleliSametSuprametric x 1) (jleliSametSuprametric 0 1)) + 1
    have hM_pos : 0 < M := by
      have h0 : 0 ≤ jleliSametSuprametric x 0 := jleliSametSuprametric_nonneg x 0
      have h1 : jleliSametSuprametric x 0 ≤
          max (jleliSametSuprametric x 0)
            (max (jleliSametSuprametric x 1) (jleliSametSuprametric 0 1)) := le_max_left _ _
      linarith
    refine hasBoundedOrbit_iff.mpr ⟨M, hM_pos, fun m n ↦ ?_⟩
    have hx0 : jleliSametSuprametric x 0 ≤ M := by
      have h1 : jleliSametSuprametric x 0 ≤
          max (jleliSametSuprametric x 0)
            (max (jleliSametSuprametric x 1) (jleliSametSuprametric 0 1)) := le_max_left _ _
      linarith
    have hx1 : jleliSametSuprametric x 1 ≤ M := by
      have h1 : jleliSametSuprametric x 1 ≤
          max (jleliSametSuprametric x 0)
            (max (jleliSametSuprametric x 1) (jleliSametSuprametric 0 1)) :=
        (le_max_left _ _).trans (le_max_right _ _)
      linarith
    have h01 : jleliSametSuprametric 0 1 ≤ M := by
      have h1 : jleliSametSuprametric 0 1 ≤
          max (jleliSametSuprametric x 0)
            (max (jleliSametSuprametric x 1) (jleliSametSuprametric 0 1)) :=
        (le_max_right _ _).trans (le_max_right _ _)
      linarith
    rcases horb_mem x m with hm | hm | hm <;> rcases horb_mem x n with hn | hn | hn <;>
      rw [hm, hn]
    · rw [jleliSametSuprametric_self]; exact hM_pos.le
    · exact hx1
    · exact hx0
    · rw [jleliSametSuprametric_symm]; exact hx1
    · rw [jleliSametSuprametric_self]; exact hM_pos.le
    · rw [jleliSametSuprametric_symm]; exact h01
    · rw [jleliSametSuprametric_symm]; exact hx0
    · exact h01
    · rw [jleliSametSuprametric_self]; exact hM_pos.le
  obtain ⟨huniq, hconv⟩ :=
    corollary1_suprametric isSuprametric_one_jleliSametSuprametric
      isComplete_jleliSametSuprametric hθ hcontr horb
  exact ⟨T, θ, hnonconst, hnot_matko, isSuprametric_one_jleliSametSuprametric,
    isComplete_jleliSametSuprametric, not_isBMetric_jleliSametSuprametric,
    hθ, hcontr, horb, huniq, hconv 0 hT0⟩

/-- **Separating non-vacuity witness on `BMetric.expSuprametric`**: on the non-discrete complete
$1$-suprametric space $(\mathbb{R}, \mathrm{expSuprametric})$ (which is not an $s$-$b$-metric for
any $s \in \mathbb{R}$), the scaling map $T(x) = x / 2$ with $\theta(t) = t / 2$ has an infinite
non-constant Picard orbit from $1$ and satisfies all hypotheses and conclusions of Theorem 3 and
Corollary 1. -/
theorem theorem3_nonvacuous_on_expSuprametric :
    IsSuprametric 1 expSuprametric ∧
      IsComplete expSuprametric ∧
      (∀ s : ℝ, ¬ IsBMetric s expSuprametric) ∧
      IsComparisonFunction (fun t : ℝ ↦ (1 / 2) * t) ∧
      (∀ x y : ℝ,
        expSuprametric ((fun z : ℝ ↦ z / 2) x) ((fun z : ℝ ↦ z / 2) y) ≤
          (1 / 2) * max (expSuprametric x y)
            (max (expSuprametric x ((fun z : ℝ ↦ z / 2) x))
              (expSuprametric y ((fun z : ℝ ↦ z / 2) y)))) ∧
      HasBoundedOrbits expSuprametric (fun x : ℝ ↦ x / 2) ∧
      (∀ m n : ℕ, m ≠ n → ((fun x : ℝ ↦ x / 2)^[m]) 1 ≠ ((fun x : ℝ ↦ x / 2)^[n]) 1) ∧
      (∃! ξ : ℝ, Function.IsFixedPt (fun x : ℝ ↦ x / 2) ξ) ∧
      ∀ x : ℝ, ConvergesTo expSuprametric (fun n : ℕ ↦ ((fun z : ℝ ↦ z / 2)^[n]) x) 0 := by
  have hθ : IsComparisonFunction (fun t : ℝ ↦ (1 / 2) * t) :=
    isCiricMatkowskiContraction_expSuprametric_half.isComparisonFunction
  have hcontr : ∀ x y : ℝ,
      expSuprametric ((fun z : ℝ ↦ z / 2) x) ((fun z : ℝ ↦ z / 2) y) ≤
        (1 / 2) * max (expSuprametric x y)
          (max (expSuprametric x ((fun z : ℝ ↦ z / 2) x))
            (expSuprametric y ((fun z : ℝ ↦ z / 2) y))) :=
    isCiricMatkowskiContraction_expSuprametric_half.dist_le
  have hsup : IsBSuprametric 1 1 expSuprametric :=
    isSuprametric_one_expSuprametric.isBSuprametric_one
  have horb : HasBoundedOrbits expSuprametric (fun x : ℝ ↦ x / 2) :=
    fun x ↦ hsup.hasBoundedOrbit_of_isCauchySeq_iterate
      (isBSuprametricMatkowskiContraction_expSuprametric_half.isCauchySeq_iterate hsup x)
  obtain ⟨huniq, hconv⟩ :=
    corollary1_suprametric isSuprametric_one_expSuprametric
      isComplete_expSuprametric hθ hcontr horb
  exact ⟨isSuprametric_one_expSuprametric, isComplete_expSuprametric,
    not_isBMetric_expSuprametric, hθ, hcontr, horb,
    fun _ _ hmn ↦ half_iterate_one_ne hmn, huniq, hconv 0 (by simp [Function.IsFixedPt])⟩

/-- **Non-vacuity witness for Theorem 2 (`theorem2_karapinar`)**: on the complete
$(1/2, 2)$-interpolative metric space $(\mathbb{R}, \mathrm{sqDist})$, the scaling map
$T(x) = x / 2$ with $c$-comparison function $\theta(t) = t / 4$ has an infinite non-constant
Picard orbit from $1$ and satisfies all hypotheses and conclusions of `theorem2_karapinar`
unconditionally. -/
theorem theorem2_nonvacuous_on_sqDist :
    IsInterpolativeMetric (1 / 2) 2 sqDist ∧
      IsNonnegInterpolativeMetric (1 / 2) 2 sqDist ∧
      ¬ IsBMetric 1 sqDist ∧
      IsComplete sqDist ∧
      IsCComparisonFunction (fun t : ℝ ↦ (1 / 4) * t) ∧
      (∀ x y : ℝ,
        sqDist ((fun z : ℝ ↦ z / 2) x) ((fun z : ℝ ↦ z / 2) y) ≤
          (1 / 4) * max (sqDist x y)
            (max (sqDist x ((fun z : ℝ ↦ z / 2) x))
              (sqDist y ((fun z : ℝ ↦ z / 2) y)))) ∧
      (∀ m n : ℕ, m ≠ n → ((fun x : ℝ ↦ x / 2)^[m]) 1 ≠ ((fun x : ℝ ↦ x / 2)^[n]) 1) ∧
      (∃! ξ : ℝ, Function.IsFixedPt (fun x : ℝ ↦ x / 2) ξ) ∧
      ∀ x : ℝ, ConvergesTo sqDist (fun n : ℕ ↦ ((fun z : ℝ ↦ z / 2)^[n]) x) 0 := by
  have hnonneg : IsNonnegInterpolativeMetric (1 / 2) 2 sqDist :=
    isInterpolativeMetric_sqDist.isNonnegInterpolativeMetric
  have hθ : IsCComparisonFunction (fun t : ℝ ↦ (1 / 4) * t) :=
    isCComparisonFunction_const_mul (by norm_num) (by norm_num)
  have hcontr : ∀ x y : ℝ,
      sqDist ((fun z : ℝ ↦ z / 2) x) ((fun z : ℝ ↦ z / 2) y) ≤
        (1 / 4) * max (sqDist x y)
          (max (sqDist x ((fun z : ℝ ↦ z / 2) x))
            (sqDist y ((fun z : ℝ ↦ z / 2) y))) := by
    intro x y
    have heq : sqDist (x / 2) (y / 2) = (1 / 4) * sqDist x y := by
      simp only [sqDist_apply]
      ring
    rw [heq]
    have hmax : sqDist x y ≤
        max (sqDist x y) (max (sqDist x (x / 2)) (sqDist y (y / 2))) := le_max_left _ _
    linarith
  obtain ⟨huniq, hconv⟩ :=
    theorem2_karapinar hnonneg isComplete_sqDist hθ hcontr
  exact ⟨isInterpolativeMetric_sqDist, hnonneg, not_isBMetric_one_sqDist,
    isComplete_sqDist, hθ, hcontr, fun _ _ hmn ↦ half_iterate_one_ne hmn,
    huniq, hconv 0 (by simp [Function.IsFixedPt])⟩

end NonVacuity

end Papers.arxiv_2506_11205
