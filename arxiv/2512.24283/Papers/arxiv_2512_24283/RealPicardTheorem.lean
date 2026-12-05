module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander I. Bufetov, Ilya I. Zavolokin,
   "On the Picard-Lindelöf Argument and the Banach-Caccioppoli Contraction Mapping Principle",
   arXiv:2512.24283, https://arxiv.org/abs/2512.24283. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.ChainContraction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2512_24283.RealVolterraJet

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Real Picard-Lindelöf Theorem via Chain Contractions

Formalization of Sections 3.1 and 3.3–3.5 of A. I. Bufetov and I. I. Zavolokin,
*On the Picard-Lindelöf Argument and the Banach-Caccioppoli Contraction Mapping Principle*
(`arXiv:2512.24283`, `Picard-301225.tex`, lines 223–252 and
292–344), over any real Banach space `E` and specialized to `EuclideanSpace ℝ (Fin d)`:

1. **Metric hierarchy and completeness of `H_j`** (Section 3.3): `realJetDist_zero_eq_dist`,
   `realJetDist_le_mul_succ`, `realJetMetricSpace`, and `completeSpace_realJetSubspace`, plus the
   Remark 9 quotient-continuity counterexample `realJet_quotient_not_continuous_counterexample`.
2. **Nested images and step-contraction estimates** (Sections 3.4–3.5):
   `norm_realPicardOp_sub_y₀_le_radius_mul`, `realPicardOp_mapsTo_succ`,
   `realJetBound_realPicardOp_le`, `realJetDist_realPicardOp_le`, `realPicardChain`, and
   `realPicard_isChainContraction`.
3. **Real Picard-Lindelöf Theorem** (Sections 3.1 and 3.5):
   - `realPicard_existsUnique_fixedPt` and `realPicardSolution`: existence and uniqueness of the
     fixed point `y^∞ ∈ ⋂ j, H_j`.
   - `realPicardSolution_solves_cauchyProblem`: `y^∞` is `C^1` on `[t₀ - α, t₀ + α]`, solves the
     Cauchy problem `y(t₀) = y₀`, `y'(t) = f(t, y(t))`, and is unique among all continuous
     solutions on `[t₀ - α, t₀ + α]` differentiable on `(t₀ - α, t₀ + α)`.
   - `realPicard_tendsto_iterate`, `realPicard_factorial_rate_le`,
     `realPicard_const_factorial_rate_le`, `realPicard_euclidean`, and
     `realPicard_nondegenerate_witness`: uniform convergence of Picard iterates,
     `O((α L)^n / n!)` convergence rate, full Euclidean Theorem 1 bundle, and a non-degenerate
     witness on `EuclideanSpace ℝ (Fin 2)`.
   - `realPicard_rate_M_counterexample`: counterexample showing that replacing `dist (P y) y` by `M`
     in the convergence rate bound fails for general initial curves `y ∈ H_0`.

## Main declarations

- `Papers.«arxiv-2512.24283».realJetDist_zero_eq_dist`
- `Papers.«arxiv-2512.24283».realJetDist_le_mul_succ`
- `Papers.«arxiv-2512.24283».realJetMetricSpace`
- `Papers.«arxiv-2512.24283».completeSpace_realJetSubspace`
- `Papers.«arxiv-2512.24283».realPicardOp_mapsTo_succ`
- `Papers.«arxiv-2512.24283».realJetBound_realPicardOp_le`
- `Papers.«arxiv-2512.24283».realJetDist_realPicardOp_le`
- `Papers.«arxiv-2512.24283».realPicardChain`
- `Papers.«arxiv-2512.24283».realPicard_isChainContraction`
- `Papers.«arxiv-2512.24283».realPicard_existsUnique_fixedPt`
- `Papers.«arxiv-2512.24283».realPicardSolution`
- `Papers.«arxiv-2512.24283».realPicardSolution_solves_cauchyProblem`
- `Papers.«arxiv-2512.24283».realPicard_tendsto_iterate`
- `Papers.«arxiv-2512.24283».realPicard_factorial_rate_le`
- `Papers.«arxiv-2512.24283».realPicard_const_factorial_rate_le`
- `Papers.«arxiv-2512.24283».realPicard_euclidean`
- `Papers.«arxiv-2512.24283».realPicard_nondegenerate_witness`
- `Papers.«arxiv-2512.24283».realPicard_rate_M_counterexample`
- `Papers.«arxiv-2512.24283».realJet_quotient_not_continuous_counterexample`

## Source correspondence

- `Picard-301225.tex`, Section 3:
  - Section 3.1 (`\label{Cauchy problem}`, lines 223–252):
    `realPicardSolution_solves_cauchyProblem`, `realPicard_euclidean`,
    `realPicard_nondegenerate_witness`, `realPicard_rate_M_counterexample`.
  - Section 3.3 (Remark 9, lines 292–318): `realJetDist_zero_eq_dist`, `realJetDist_le_mul_succ`,
    `realJetMetricSpace`, `completeSpace_realJetSubspace`,
    `realJet_quotient_not_continuous_counterexample`.
  - Section 3.4 (lines 319–326): `norm_realPicardOp_sub_y₀_le_radius_mul`,
    `realPicardOp_mapsTo_succ`, `realJetBound_realPicardOp_le`.
  - Section 3.5 (lines 327–344): `realJetDist_realPicardOp_le`, `realPicardChain`,
    `realPicard_isChainContraction`, `realPicard_existsUnique_fixedPt`,
    `realPicard_tendsto_iterate`, `realPicard_factorial_rate_le`,
    `realPicard_const_factorial_rate_le`.

## Formalization notes

- In `Picard-301225.tex` (`arXiv:2512.24283v1`), Section 3.1 (line 239) and Section 3.5 (line 341),
  the Picard convergence estimate for an arbitrary initial curve `y ∈ H_0` is stated with the
  vector-field bound `M` in place of `d_0(P y, y)` (or `α M` when `y(t) ≡ y_0`). For `t_0 = 0`,
  `y_0 = 0`, `a = b = 1`, `L = 1/10`, `M = 1/100`, `f(t, y) = y/100`, and `y(t) = -t ∈ H_0`,
  one has `y^∞ = 0` and `d_0(y^1, y^∞) = 1/200 > e^{1/10} (1/10) (1/100)`
  (`realPicard_rate_M_counterexample`), whereas `realPicard_factorial_rate_le` holds with
  `d_0(P y, y)`.
- In `Picard-301225.tex` (`arXiv:2512.24283v1`), Section 3.3 (Remark 9, lines 293–299), it is
  stated that for `y_0, y_1, y_2 ∈ H_j`, the quotients
  `u_{10}(t) = (y_1(t) - y_0(t)) / (t - t_0)^j` and `u_{20}(t) = (y_2(t) - y_0(t)) / (t - t_0)^j`
  belong to `C[t_0 - α, t_0 + α]`. For `f(t, y) = 1`, `t_0 = 0`, `y_0 = 0`, `a = b = 1`, `L = 0`,
  `M = 1`, `y_0(t) ≡ 0`, and `y_1(t) = t sin(log |t|)` (extended by `0` at `t = 0`), both curves
  lie in `H_1`, yet `(y_1(t) - y_0(t)) / t = sin(log |t|)` oscillates between `0` and `-1` near
  `0` and admits no continuous extension (`realJet_quotient_not_continuous_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2512_24283

open Filter Topology

section MetricHierarchyAndCompleteness

/-- Coincidence of the level-`0` jet metric `realJetDist ... 0` with the uniform metric on
`RealPicardBase`. -/
theorem realJetDist_zero_eq_dist {E : Type*} [NormedAddCommGroup E]
    {t₀ : ℝ} {y₀ : E} {a b M : ℝ} (hα : 0 < picardRadius a b M)
    (x y : RealPicardBase t₀ y₀ a b M) :
    realJetDist t₀ y₀ a b M 0 x y = dist x y := by
  have : Nonempty (OffCenterReal t₀ (picardRadius a b M)) := nonempty_offCenterReal hα
  have hle : realJetDist t₀ y₀ a b M 0 x y ≤ dist x y := by
    refine ciSup_le fun t ↦ ?_
    simpa only [pow_zero, div_one] using x.norm_sub_le_dist y t.1
  have hge : dist x y ≤ realJetDist t₀ y₀ a b M 0 x y := by
    refine RealPicardBase.dist_le_of_forall (realJetDist_nonneg hα 0 x y) fun t ↦ ?_
    by_cases ht : t.1 = t₀
    · rw [x.at_t₀ t ht, y.at_t₀ t ht, sub_self, norm_zero]
      exact realJetDist_nonneg hα 0 x y
    · have hbdd : BddAbove (Set.range fun s : OffCenterReal t₀ (picardRadius a b M) ↦
          ‖x s.1 - y s.1‖ / |s.1.1 - t₀| ^ 0) :=
        ⟨dist x y, by
          rintro _ ⟨s, rfl⟩
          simpa only [pow_zero, div_one] using x.norm_sub_le_dist y s.1⟩
      have hsup := le_ciSup hbdd ⟨t, ht⟩
      simpa only [pow_zero, div_one, realJetDist_def] using hsup
  exact le_antisymm hle hge

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E → E} {t₀ : ℝ} {y₀ : E} {a b L M : ℝ}

/-- Inclusion Lipschitz bound `d_j(x, y) ≤ α * d_{j+1}(x, y)` for `x, y ∈ H_{j+1}`. -/
theorem realJetDist_le_mul_succ (hf : RealPicardHyp f t₀ y₀ a b L M) (j : ℕ)
    {x y : RealPicardBase t₀ y₀ a b M}
    (hx : x ∈ realJetSubspace hf (j + 1)) (hy : y ∈ realJetSubspace hf (j + 1)) :
    realJetDist t₀ y₀ a b M j x y ≤
      picardRadius a b M * realJetDist t₀ y₀ a b M (j + 1) x y := by
  have : Nonempty (OffCenterReal t₀ (picardRadius a b M)) :=
    nonempty_offCenterReal hf.picardRadius_pos
  refine ciSup_le fun t ↦ ?_
  have hpos : 0 < |t.1.1 - t₀| := abs_pos.mpr (sub_ne_zero.mpr t.2)
  have h1 : ‖x t.1 - y t.1‖ / |t.1.1 - t₀| ^ j ≤
      realJetDist t₀ y₀ a b M (j + 1) x y * |t.1.1 - t₀| := by
    rw [div_le_iff₀ (pow_pos hpos j)]
    exact (norm_sub_le_realJetDist hf hx hy t.1).trans_eq (by rw [pow_succ]; ring)
  exact h1.trans ((mul_le_mul_of_nonneg_left (abs_sub_t₀_le_radius t.1)
    (realJetDist_nonneg hf.picardRadius_pos (j + 1) x y)).trans_eq (mul_comm _ _))

/-- `MetricSpace` structure on each jet-vanishing subspace `realJetSubspace hf j` induced by
`realJetDist` (kept as a `def` rather than a global `instance` to avoid clashing with the ambient
subtype metric `Subtype.instMetricSpace`). -/
@[instance_reducible]
noncomputable def realJetMetricSpace (hf : RealPicardHyp f t₀ y₀ a b L M) (j : ℕ) :
    MetricSpace (realJetSubspace hf j) where
  dist x y := realJetDist t₀ y₀ a b M j x.1 y.1
  dist_self x := by
    have : Nonempty (OffCenterReal t₀ (picardRadius a b M)) :=
      nonempty_offCenterReal hf.picardRadius_pos
    simp [realJetDist_def]
  dist_comm x y := by simp only [realJetDist_def, norm_sub_rev]
  dist_triangle x y z := by
    have : Nonempty (OffCenterReal t₀ (picardRadius a b M)) :=
      nonempty_offCenterReal hf.picardRadius_pos
    refine ciSup_le fun t ↦ ?_
    have hden : 0 < |t.1.1 - t₀| ^ j := pow_pos (abs_pos.mpr (sub_ne_zero.mpr t.2)) j
    calc
      ‖x.1 t.1 - z.1 t.1‖ / |t.1.1 - t₀| ^ j
          ≤ (‖x.1 t.1 - y.1 t.1‖ + ‖y.1 t.1 - z.1 t.1‖) / |t.1.1 - t₀| ^ j :=
        div_le_div_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) hden.le
      _ = ‖x.1 t.1 - y.1 t.1‖ / |t.1.1 - t₀| ^ j + ‖y.1 t.1 - z.1 t.1‖ / |t.1.1 - t₀| ^ j :=
        add_div _ _ _
      _ ≤ realJetDist t₀ y₀ a b M j x.1 y.1 + realJetDist t₀ y₀ a b M j y.1 z.1 :=
        add_le_add (le_ciSup (bddAbove_realJetDist hf j x.2 y.2) t)
          (le_ciSup (bddAbove_realJetDist hf j y.2 z.2) t)
  eq_of_dist_eq_zero {x y} hxy := by
    ext t
    by_cases ht : t.1 = t₀
    · rw [x.1.at_t₀ t ht, y.1.at_t₀ t ht]
    · have hle : ‖x.1 t - y.1 t‖ ≤ 0 := by
        have h1 := norm_sub_le_realJetDist hf x.2 y.2 t
        rwa [hxy, zero_mul] at h1
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

private lemma realJetSubspace_dist_eq (hf : RealPicardHyp f t₀ y₀ a b L M) (j : ℕ)
    (x y : realJetSubspace hf j) :
    @dist _ (realJetMetricSpace hf j).toDist x y =
      realJetDist t₀ y₀ a b M j x.1 y.1 := rfl

private lemma integral_pow_sub_right (t₀ t : ℝ) (j : ℕ) :
    (∫ s in t₀..t, (s - t₀) ^ j) = (t - t₀) ^ (j + 1) / (j + 1 : ℝ) := by
  have hderiv : ∀ s ∈ Set.uIcc t₀ t,
      HasDerivAt (fun x : ℝ ↦ (x - t₀) ^ (j + 1) / (j + 1 : ℝ)) ((s - t₀) ^ j) s := by
    intro s _
    have hne : (j : ℝ) + 1 ≠ 0 := by positivity
    have h1 := (((hasDerivAt_id s).sub_const t₀).pow (j + 1)).const_mul ((j + 1 : ℝ)⁻¹)
    have hval : (j + 1 : ℝ)⁻¹ * (((j + 1 : ℕ) : ℝ) * (s - t₀) ^ (j + 1 - 1) * 1) =
        (s - t₀) ^ j := by
      rw [Nat.add_sub_cancel, Nat.cast_add_one]; field_simp
    have h1' : HasDerivAt (fun x : ℝ ↦ (x - t₀) ^ (j + 1) / (j + 1 : ℝ)) ((s - t₀) ^ j) s := by
      simpa only [Pi.pow_apply, id_eq, div_eq_mul_inv, mul_comm _ ((j + 1 : ℝ)⁻¹), hval]
        using h1
    exact h1'
  have hcont : Continuous (fun s : ℝ ↦ (s - t₀) ^ j) :=
    (continuous_id.sub continuous_const).pow j
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable t₀ t)
  simp only [sub_self, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
    zero_pow, zero_div, sub_zero] at hftc
  exact hftc

private lemma integral_pow_sub_left (t₀ t : ℝ) (j : ℕ) :
    (∫ s in t..t₀, (t₀ - s) ^ j) = (t₀ - t) ^ (j + 1) / (j + 1 : ℝ) := by
  have hderiv : ∀ s ∈ Set.uIcc t t₀,
      HasDerivAt (fun x : ℝ ↦ -((t₀ - x) ^ (j + 1) / (j + 1 : ℝ))) ((t₀ - s) ^ j) s := by
    intro s _
    have hsub : HasDerivAt (fun x : ℝ ↦ t₀ - x) (0 - 1) s :=
      (hasDerivAt_const s t₀).sub (hasDerivAt_id s)
    rw [zero_sub] at hsub
    have hne : (j : ℝ) + 1 ≠ 0 := by positivity
    have h1 := (hasDerivAt_const s (0 : ℝ)).sub ((hsub.pow (j + 1)).const_mul ((j + 1 : ℝ)⁻¹))
    convert h1 using 1
    · ext x; simp [div_eq_mul_inv, mul_comm]
    · rw [Nat.add_sub_cancel, Nat.cast_add_one]; field_simp; ring
  have hcont : Continuous (fun s : ℝ ↦ (t₀ - s) ^ j) :=
    (continuous_const.sub continuous_id).pow j
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable t t₀)
  simp only [sub_self, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
    zero_pow, zero_div, neg_zero, zero_sub, neg_neg] at hftc
  exact hftc

private lemma norm_integral_lipschitz_le (hf : RealPicardHyp f t₀ y₀ a b L M)
    (x y : RealPicardBase t₀ y₀ a b M) {C : ℝ} {j : ℕ}
    (hxy : ∀ s : Set.Icc (t₀ - picardRadius a b M) (t₀ + picardRadius a b M),
      ‖x s - y s‖ ≤ C * |s.1 - t₀| ^ j)
    (t : Set.Icc (t₀ - picardRadius a b M) (t₀ + picardRadius a b M)) :
    ‖∫ s in t₀..t.1,
      (f (realIntervalProj t₀ (picardRadius a b M) hf.picardRadius_pos s).1
        (x (realIntervalProj t₀ (picardRadius a b M) hf.picardRadius_pos s)) -
       f (realIntervalProj t₀ (picardRadius a b M) hf.picardRadius_pos s).1
        (y (realIntervalProj t₀ (picardRadius a b M) hf.picardRadius_pos s)))‖ ≤
      (L / (j + 1 : ℝ)) * C * |t.1 - t₀| ^ (j + 1) := by
  let proj := realIntervalProj t₀ (picardRadius a b M) hf.picardRadius_pos
  have hpt : ∀ s ∈ Set.uIcc t₀ t.1,
      ‖f (proj s).1 (x (proj s)) - f (proj s).1 (y (proj s))‖ ≤ (L * C) * |s - t₀| ^ j := by
    intro s hs
    have hval := realIntervalProj_coe_of_mem_uIcc hf.picardRadius_pos t.2 hs
    have hmx := realPicardProj_mem_box hf x s
    have hmy := realPicardProj_mem_box hf y s
    calc
      ‖f (proj s).1 (x (proj s)) - f (proj s).1 (y (proj s))‖
          ≤ L * ‖x (proj s) - y (proj s)‖ := hf.lipschitzOn _ hmx.1 _ hmx.2 _ hmy.2
      _ ≤ L * (C * |(proj s).1 - t₀| ^ j) := mul_le_mul_of_nonneg_left (hxy _) hf.L_nonneg
      _ = (L * C) * |s - t₀| ^ j := by rw [hval]; ring
  rcases le_total t₀ t.1 with ht | ht
  · have hcont : Continuous (fun s : ℝ ↦ (L * C) * (s - t₀) ^ j) :=
      continuous_const.mul ((continuous_id.sub continuous_const).pow j)
    have hnorm' : ‖∫ s in t₀..t.1, (f (proj s).1 (x (proj s)) - f (proj s).1 (y (proj s)))‖ ≤
        ∫ s in t₀..t.1, (L * C) * (s - t₀) ^ j := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht
        (Filter.Eventually.of_forall fun s hs ↦ ?_) (hcont.intervalIntegrable t₀ t.1)
      have h1 := hpt s ((Set.uIcc_of_le ht).symm ▸ Set.Ioc_subset_Icc_self hs)
      rwa [abs_of_nonneg (sub_nonneg.mpr hs.1.le)] at h1
    rw [intervalIntegral.integral_const_mul, integral_pow_sub_right] at hnorm'
    rw [abs_of_nonneg (sub_nonneg.mpr ht)]
    exact hnorm'.trans_eq (by ring)
  · rw [← norm_neg, ← intervalIntegral.integral_symm]
    have hcont : Continuous (fun s : ℝ ↦ (L * C) * (t₀ - s) ^ j) :=
      continuous_const.mul ((continuous_const.sub continuous_id).pow j)
    have hnorm' : ‖∫ s in t.1..t₀, (f (proj s).1 (x (proj s)) - f (proj s).1 (y (proj s)))‖ ≤
        ∫ s in t.1..t₀, (L * C) * (t₀ - s) ^ j := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht
        (Filter.Eventually.of_forall fun s hs ↦ ?_) (hcont.intervalIntegrable t.1 t₀)
      have hs_u : s ∈ Set.uIcc t₀ t.1 :=
        Set.uIcc_comm t.1 t₀ ▸ ((Set.uIcc_of_le ht).symm ▸ Set.Ioc_subset_Icc_self hs)
      have h1 := hpt s hs_u
      rwa [abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub] at h1
    rw [intervalIntegral.integral_const_mul, integral_pow_sub_left] at hnorm'
    rw [abs_of_nonpos (sub_nonpos.mpr ht), neg_sub]
    exact hnorm'.trans_eq (by ring)

private lemma norm_realPicardOp_sub_le_div (hf : RealPicardHyp f t₀ y₀ a b L M) {j : ℕ}
    {x y : RealPicardBase t₀ y₀ a b M}
    (hx : x ∈ realJetSubspace hf j) (hy : y ∈ realJetSubspace hf j)
    (t : Set.Icc (t₀ - picardRadius a b M) (t₀ + picardRadius a b M)) :
    ‖realPicardOp hf x t - realPicardOp hf y t‖ ≤
      (L / (j + 1 : ℝ)) * realJetDist t₀ y₀ a b M j x y * |t.1 - t₀| ^ (j + 1) := by
  let proj := realIntervalProj t₀ (picardRadius a b M) hf.picardRadius_pos
  have hx_int : IntervalIntegrable _ MeasureTheory.volume t₀ t.1 :=
    (continuous_realPicardIntegrand hf x).intervalIntegrable t₀ t.1
  have hy_int : IntervalIntegrable _ MeasureTheory.volume t₀ t.1 :=
    (continuous_realPicardIntegrand hf y).intervalIntegrable t₀ t.1
  rw [realPicardOp_apply_proj, realPicardOp_apply_proj, add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_sub hx_int hy_int]
  exact norm_integral_lipschitz_le hf x y (norm_sub_le_realJetDist hf hx hy) t

private lemma abs_realJetBound_sub_le (hf : RealPicardHyp f t₀ y₀ a b L M) (j : ℕ)
    {x y : RealPicardBase t₀ y₀ a b M}
    (hx : x ∈ realJetSubspace hf j) (hy : y ∈ realJetSubspace hf j) :
    |realJetBound hf j x - realJetBound hf j y| ≤
      (1 + picardRadius a b M * L) * realJetDist t₀ y₀ a b M j x y := by
  have : Nonempty (OffCenterReal t₀ (picardRadius a b M)) :=
    nonempty_offCenterReal hf.picardRadius_pos
  have h1 : ∀ u v : RealPicardBase t₀ y₀ a b M,
      u ∈ realJetSubspace hf j → v ∈ realJetSubspace hf j →
      realJetBound hf j u - realJetBound hf j v ≤
        (1 + picardRadius a b M * L) * realJetDist t₀ y₀ a b M j u v := by
    intro u v hu hv
    have hsup : realJetBound hf j u ≤
        realJetBound hf j v + (1 + picardRadius a b M * L) * realJetDist t₀ y₀ a b M j u v := by
      refine ciSup_le fun t ↦ ?_
      have hden : 0 < |t.1.1 - t₀| ^ j := pow_pos (abs_pos.mpr (sub_ne_zero.mpr t.2)) j
      have htri : ‖realPicardOp hf u t.1 - u t.1‖ ≤
          ‖realPicardOp hf v t.1 - v t.1‖ + ‖u t.1 - v t.1‖ +
            ‖realPicardOp hf u t.1 - realPicardOp hf v t.1‖ := by
        have heq : realPicardOp hf u t.1 - u t.1 =
            (realPicardOp hf v t.1 - v t.1) + (v t.1 - u t.1) +
              (realPicardOp hf u t.1 - realPicardOp hf v t.1) := by abel
        have hvu : ‖v t.1 - u t.1‖ = ‖u t.1 - v t.1‖ := norm_sub_rev _ _
        rw [heq]
        exact ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans_eq
          (by rw [hvu])
      have hdiv_le : L / (j + 1 : ℝ) ≤ L :=
        div_le_self hf.L_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j])
      have hp_t : ‖realPicardOp hf u t.1 - realPicardOp hf v t.1‖ ≤
          (picardRadius a b M * L * realJetDist t₀ y₀ a b M j u v) * |t.1.1 - t₀| ^ j := by
        calc
          ‖realPicardOp hf u t.1 - realPicardOp hf v t.1‖
              ≤ (L / (j + 1 : ℝ)) * realJetDist t₀ y₀ a b M j u v * |t.1.1 - t₀| ^ (j + 1) :=
            norm_realPicardOp_sub_le_div hf hu hv t.1
          _ = ((L / (j + 1 : ℝ)) * |t.1.1 - t₀| * realJetDist t₀ y₀ a b M j u v) *
                |t.1.1 - t₀| ^ j := by rw [pow_succ]; ring
          _ ≤ (picardRadius a b M * L * realJetDist t₀ y₀ a b M j u v) * |t.1.1 - t₀| ^ j := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right ?_ (realJetDist_nonneg hf.picardRadius_pos j u v))
              hden.le
            exact (mul_le_mul hdiv_le (abs_sub_t₀_le_radius t.1) (abs_nonneg _)
              hf.L_nonneg).trans_eq (mul_comm _ _)
      rw [div_le_iff₀ hden]
      calc
        ‖realPicardOp hf u t.1 - u t.1‖
            ≤ ‖realPicardOp hf v t.1 - v t.1‖ + ‖u t.1 - v t.1‖ +
                ‖realPicardOp hf u t.1 - realPicardOp hf v t.1‖ := htri
        _ ≤ realJetBound hf j v * |t.1.1 - t₀| ^ j +
              realJetDist t₀ y₀ a b M j u v * |t.1.1 - t₀| ^ j +
              (picardRadius a b M * L * realJetDist t₀ y₀ a b M j u v) * |t.1.1 - t₀| ^ j :=
          add_le_add (add_le_add (norm_realPicardOp_sub_le_realJetBound hf hv t.1)
            (norm_sub_le_realJetDist hf hu hv t.1)) hp_t
        _ = (realJetBound hf j v + (1 + picardRadius a b M * L) * realJetDist t₀ y₀ a b M j u v) *
              |t.1.1 - t₀| ^ j := by ring
    linarith
  rw [abs_le]
  refine ⟨?_, h1 x y hx hy⟩
  have h2 := h1 y x hy hx
  rw [show realJetDist t₀ y₀ a b M j y x = realJetDist t₀ y₀ a b M j x y from
    by simp only [realJetDist_def, norm_sub_rev]] at h2
  linarith

private lemma dist_le_pow_mul_realJetDist (hf : RealPicardHyp f t₀ y₀ a b L M) (j : ℕ)
    {x y : RealPicardBase t₀ y₀ a b M}
    (hx : x ∈ realJetSubspace hf j) (hy : y ∈ realJetSubspace hf j) :
    dist x y ≤ picardRadius a b M ^ j * realJetDist t₀ y₀ a b M j x y := by
  induction j with
  | zero => rw [pow_zero, one_mul, realJetDist_zero_eq_dist hf.picardRadius_pos]
  | succ j ih =>
    calc
      dist x y ≤ picardRadius a b M ^ j * realJetDist t₀ y₀ a b M j x y :=
        ih (realJetSubspace_antitone hf (Nat.le_succ j) hx)
          (realJetSubspace_antitone hf (Nat.le_succ j) hy)
      _ ≤ picardRadius a b M ^ j * (picardRadius a b M * realJetDist t₀ y₀ a b M (j + 1) x y) :=
        mul_le_mul_of_nonneg_left (realJetDist_le_mul_succ hf j hx hy)
          (pow_nonneg hf.picardRadius_pos.le j)
      _ = picardRadius a b M ^ (j + 1) * realJetDist t₀ y₀ a b M (j + 1) x y := by
        rw [pow_succ]; ring

/-- Completeness of every jet-vanishing subspace `realJetSubspace hf j` under
`realJetMetricSpace hf j` (Section 3.3, lines 300–318). -/
theorem completeSpace_realJetSubspace [CompleteSpace E]
    (hf : RealPicardHyp f t₀ y₀ a b L M) (j : ℕ) :
    @CompleteSpace (realJetSubspace hf j) (realJetMetricSpace hf j).toUniformSpace := by
  refine @Metric.complete_of_cauchySeq_tendsto _
    (realJetMetricSpace hf j).toPseudoMetricSpace fun u hu ↦ ?_
  have hu' : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      realJetDist t₀ y₀ a b M j (u m).1 (u n).1 < ε :=
    (@Metric.cauchySeq_iff _ _
      (realJetMetricSpace hf j).toPseudoMetricSpace _ _).mp hu
  have hcauchy0 : CauchySeq (fun n ↦ (u n).1) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let c : ℝ := picardRadius a b M ^ j + 1
    have hc : 0 < c := by positivity [hf.picardRadius_pos]
    obtain ⟨N, hN⟩ := hu' (ε / c) (div_pos hε hc)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    calc
      dist (u m).1 (u n).1 ≤ picardRadius a b M ^ j * realJetDist t₀ y₀ a b M j (u m).1 (u n).1 :=
        dist_le_pow_mul_realJetDist hf j (u m).2 (u n).2
      _ ≤ c * realJetDist t₀ y₀ a b M j (u m).1 (u n).1 :=
        mul_le_mul_of_nonneg_right (by linarith) (realJetDist_nonneg hf.picardRadius_pos j _ _)
      _ < c * (ε / c) := mul_lt_mul_of_pos_left (hN m hm n hn) hc
      _ = ε := mul_div_cancel₀ ε hc.ne'
  obtain ⟨x, hx_lim⟩ := cauchySeq_tendsto_of_complete hcauchy0
  have hcauchyC : CauchySeq (fun n ↦ realJetBound hf j (u n).1) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let c : ℝ := 1 + picardRadius a b M * L + 1
    have hc : 0 < c := by positivity [hf.picardRadius_pos, hf.L_nonneg]
    obtain ⟨N, hN⟩ := hu' (ε / c) (div_pos hε hc)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    calc
      |realJetBound hf j (u m).1 - realJetBound hf j (u n).1|
          ≤ (1 + picardRadius a b M * L) * realJetDist t₀ y₀ a b M j (u m).1 (u n).1 :=
        abs_realJetBound_sub_le hf j (u m).2 (u n).2
      _ ≤ c * realJetDist t₀ y₀ a b M j (u m).1 (u n).1 :=
        mul_le_mul_of_nonneg_right (by linarith) (realJetDist_nonneg hf.picardRadius_pos j _ _)
      _ < c * (ε / c) := mul_lt_mul_of_pos_left (hN m hm n hn) hc
      _ = ε := mul_div_cancel₀ ε hc.ne'
  obtain ⟨C, hC_lim⟩ := cauchySeq_tendsto_of_complete hcauchyC
  have hP_cont : Continuous (realPicardOp hf) :=
    (LipschitzWith.of_dist_le' (dist_realPicardOp_le hf)).continuous
  have hx_mem : x ∈ realJetSubspace hf j := by
    rw [← bddAbove_realJetBound_iff hf j x]
    refine ⟨C, ?_⟩
    rintro _ ⟨t, rfl⟩
    have heval_pt : Continuous (fun z : RealPicardBase t₀ y₀ a b M ↦ z t.1) :=
      (continuous_eval_const t.1).comp continuous_induced_dom
    have heval : Continuous (fun z : RealPicardBase t₀ y₀ a b M ↦
        ‖realPicardOp hf z t.1 - z t.1‖ / |t.1.1 - t₀| ^ j) :=
      (continuous_norm.comp ((heval_pt.comp hP_cont).sub heval_pt)).div_const _
    exact le_of_tendsto_of_tendsto' (heval.continuousAt.tendsto.comp hx_lim) hC_lim fun n ↦
      le_ciSup ((bddAbove_realJetBound_iff hf j (u n).1).mpr (u n).2) t
  refine ⟨⟨x, hx_mem⟩, ?_⟩
  rw [@Metric.tendsto_atTop _ _
    (realJetMetricSpace hf j).toPseudoMetricSpace _]
  intro ε hε
  obtain ⟨N, hN⟩ := hu' (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [realJetSubspace_dist_eq]
  have hdist_le : realJetDist t₀ y₀ a b M j (u n).1 x ≤ ε / 2 := by
    have : Nonempty (OffCenterReal t₀ (picardRadius a b M)) :=
      nonempty_offCenterReal hf.picardRadius_pos
    refine ciSup_le fun t ↦ ?_
    have heval_pt : Continuous (fun z : RealPicardBase t₀ y₀ a b M ↦ z t.1) :=
      (continuous_eval_const t.1).comp continuous_induced_dom
    have heval : Continuous (fun z : RealPicardBase t₀ y₀ a b M ↦
        ‖(u n).1 t.1 - z t.1‖ / |t.1.1 - t₀| ^ j) :=
      (continuous_norm.comp (continuous_const.sub heval_pt)).div_const _
    refine le_of_tendsto_of_tendsto (heval.continuousAt.tendsto.comp hx_lim) tendsto_const_nhds ?_
    exact Filter.eventually_atTop.mpr ⟨N, fun m hm ↦
      (le_ciSup (bddAbove_realJetDist hf j (u n).2 (u m).2) t).trans (hN n hn m hm).le⟩
  linarith

end

end MetricHierarchyAndCompleteness

section NestedImagesAndChain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E → E} {t₀ : ℝ} {y₀ : E} {a b L M : ℝ}

/-- Uniform ball confinement bound `‖(realPicardOp hf y) t - y₀‖ ≤ picardRadius a b M * M`
(Section 3.4). -/
theorem norm_realPicardOp_sub_y₀_le_radius_mul (hf : RealPicardHyp f t₀ y₀ a b L M)
    (y : RealPicardBase t₀ y₀ a b M)
    (t : Set.Icc (t₀ - picardRadius a b M) (t₀ + picardRadius a b M)) :
    ‖(realPicardOp hf y) t - y₀‖ ≤ picardRadius a b M * M :=
  (norm_realPicardOp_sub_y₀_le hf y t).trans
    ((mul_le_mul_of_nonneg_left (abs_sub_t₀_le_radius t) hf.M_pos.le).trans_eq (mul_comm _ _))

private lemma norm_realPicardOp_iterate_sub_le (hf : RealPicardHyp f t₀ y₀ a b L M) {j : ℕ}
    {y : RealPicardBase t₀ y₀ a b M} (hy : y ∈ realJetSubspace hf j)
    (t : Set.Icc (t₀ - picardRadius a b M) (t₀ + picardRadius a b M)) :
    ‖realPicardOp hf (realPicardOp hf y) t - realPicardOp hf y t‖ ≤
      (L / (j + 1 : ℝ)) * realJetBound hf j y * |t.1 - t₀| ^ (j + 1) := by
  let proj := realIntervalProj t₀ (picardRadius a b M) hf.picardRadius_pos
  have hx_int : IntervalIntegrable _ MeasureTheory.volume t₀ t.1 :=
    (continuous_realPicardIntegrand hf (realPicardOp hf y)).intervalIntegrable t₀ t.1
  have hy_int : IntervalIntegrable _ MeasureTheory.volume t₀ t.1 :=
    (continuous_realPicardIntegrand hf y).intervalIntegrable t₀ t.1
  rw [realPicardOp_apply_proj, realPicardOp_apply_proj, add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_sub hx_int hy_int]
  exact norm_integral_lipschitz_le hf (realPicardOp hf y) y
    (norm_realPicardOp_sub_le_realJetBound hf hy) t

/-- Level-advancing invariance: `realPicardOp hf` maps `realJetSubspace hf j` into
`realJetSubspace hf (j + 1)`. -/
theorem realPicardOp_mapsTo_succ (hf : RealPicardHyp f t₀ y₀ a b L M) (j : ℕ) :
    Set.MapsTo (realPicardOp hf) (realJetSubspace hf j) (realJetSubspace hf (j + 1)) := by
  refine fun y hy ↦ ⟨(L / (j + 1 : ℝ)) * realJetBound hf j y, ?_⟩
  rintro _ ⟨t, rfl⟩
  rw [div_le_iff₀ (pow_pos (abs_pos.mpr (sub_ne_zero.mpr t.2)) (j + 1))]
  exact norm_realPicardOp_iterate_sub_le hf hy t.1

/-- Jet-discrepancy contraction bound `C_{j+1}(f, P y) ≤ (L / (j + 1)) * C_j(f, y)` for
`y ∈ H_j`. -/
theorem realJetBound_realPicardOp_le (hf : RealPicardHyp f t₀ y₀ a b L M) {j : ℕ}
    {y : RealPicardBase t₀ y₀ a b M} (hy : y ∈ realJetSubspace hf j) :
    realJetBound hf (j + 1) (realPicardOp hf y) ≤ (L / (j + 1 : ℝ)) * realJetBound hf j y := by
  have : Nonempty (OffCenterReal t₀ (picardRadius a b M)) :=
    nonempty_offCenterReal hf.picardRadius_pos
  refine ciSup_le fun t ↦ ?_
  rw [div_le_iff₀ (pow_pos (abs_pos.mpr (sub_ne_zero.mpr t.2)) (j + 1))]
  exact norm_realPicardOp_iterate_sub_le hf hy t.1

/-- Step-shifting Lipschitz bound `d_{j+1}(P x, P y) ≤ (L / (j + 1)) * d_j(x, y)` for
`x, y ∈ H_j`. -/
theorem realJetDist_realPicardOp_le (hf : RealPicardHyp f t₀ y₀ a b L M) (j : ℕ)
    {x y : RealPicardBase t₀ y₀ a b M}
    (hx : x ∈ realJetSubspace hf j) (hy : y ∈ realJetSubspace hf j) :
    realJetDist t₀ y₀ a b M (j + 1) (realPicardOp hf x) (realPicardOp hf y) ≤
      (L / (j + 1 : ℝ)) * realJetDist t₀ y₀ a b M j x y := by
  have : Nonempty (OffCenterReal t₀ (picardRadius a b M)) :=
    nonempty_offCenterReal hf.picardRadius_pos
  refine ciSup_le fun t ↦ ?_
  rw [div_le_iff₀ (pow_pos (abs_pos.mpr (sub_ne_zero.mpr t.2)) (j + 1))]
  exact norm_realPicardOp_sub_le_div hf hx hy t.1

/-- Decreasing chain `(H_j, d_j)_{j ≥ 0}` of jet-vanishing subspaces on
`RealPicardBase t₀ y₀ a b M` with constant inclusion modulus `picardRadius a b M`. -/
noncomputable def realPicardChain [CompleteSpace E] (hf : RealPicardHyp f t₀ y₀ a b L M) :
    Metric.DecreasingChain (RealPicardBase t₀ y₀ a b M) where
  space := realJetSubspace hf
  space_zero := rfl
  antitone := realJetSubspace_antitone hf
  scale := fun _ ↦ picardRadius a b M
  scale_pos := fun _ ↦ picardRadius_pos hf.a_pos hf.b_pos hf.M_pos
  instMetric := fun j ↦ realJetMetricSpace hf j
  instComplete := fun j ↦ completeSpace_realJetSubspace hf j
  dist_le_scale_mul_dist := fun j x y ↦ realJetDist_le_mul_succ hf j x.2 y.2

@[simp]
theorem realPicardChain_space [CompleteSpace E] (hf : RealPicardHyp f t₀ y₀ a b L M) :
    (realPicardChain hf).space = realJetSubspace hf :=
  rfl

@[simp]
theorem realPicardChain_scale [CompleteSpace E] (hf : RealPicardHyp f t₀ y₀ a b L M) :
    (realPicardChain hf).scale = fun _ ↦ picardRadius a b M :=
  rfl

/-- For `0 < L`, the real Picard operator `realPicardOp hf` is a `Metric.IsChainContraction`
along `realPicardChain hf` with step rates `fun j ↦ L / j` (`rate (j + 1) = L / (j + 1)`). -/
theorem realPicard_isChainContraction [CompleteSpace E]
    (hf : RealPicardHyp f t₀ y₀ a b L M) (hL : 0 < L) :
    Metric.IsChainContraction (realPicardChain hf) (realPicardOp hf)
      (fun j : ℕ ↦ L / (j : ℝ)) := by
  refine Metric.IsChainContraction.of_limsup_lt_one (fun j ↦ by positivity)
    (realPicardOp_mapsTo_succ hf)
    (fun j x y ↦ by
      change realJetDist t₀ y₀ a b M (j + 1) (realPicardOp hf x.1) (realPicardOp hf y.1) ≤
        L / ↑(j + 1) * realJetDist t₀ y₀ a b M j x.1 y.1
      rw [Nat.cast_add, Nat.cast_one]
      exact realJetDist_realPicardOp_le hf j x.2 y.2)
    ?_
  have htend0 : Filter.Tendsto (fun j : ℕ ↦ picardRadius a b M * (L / ((j : ℝ) + 1)))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [div_eq_mul_inv, mul_assoc] using (h1.const_mul L).const_mul (picardRadius a b M)
  have htend_ereal : Filter.Tendsto
      (fun j : ℕ ↦ ((picardRadius a b M * (L / ((j : ℝ) + 1)) : ℝ) : EReal))
      Filter.atTop (nhds (0 : EReal)) :=
    (EReal.continuous_coe_iff.mpr continuous_id).tendsto 0 |>.comp htend0
  simp only [realPicardChain_scale, Nat.cast_add, Nat.cast_one]
  rw [htend_ereal.limsup_eq]
  exact EReal.coe_lt_coe_iff.mpr zero_lt_one

end NestedImagesAndChain

section RealPicardLindelofTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : ℝ → E → E} {t₀ : ℝ} {y₀ : E} {a b L M : ℝ}

/-- Existence and uniqueness of a fixed point `y^∞ ∈ ⋂ j, H_j` for the real Picard operator
`realPicardOp hf` for every `0 ≤ L` (Section 3.1 / Section 3.5). -/
theorem realPicard_existsUnique_fixedPt (hf : RealPicardHyp f t₀ y₀ a b L M) :
    ∃! y_inf : RealPicardBase t₀ y₀ a b M,
      Function.IsFixedPt (realPicardOp hf) y_inf ∧ y_inf ∈ ⋂ j, realJetSubspace hf j := by
  have : Nonempty (RealPicardBase t₀ y₀ a b M) := ⟨RealPicardBase.const hf.b_pos.le⟩
  rcases eq_or_lt_of_le hf.L_nonneg with hL0 | hLpos
  · let y_inf := realPicardOp hf (RealPicardBase.const hf.b_pos.le)
    have hconst_op : ∀ y : RealPicardBase t₀ y₀ a b M, realPicardOp hf y = y_inf := by
      intro y
      have hdist : dist (realPicardOp hf y) y_inf ≤ 0 := by
        calc
          dist (realPicardOp hf y) (realPicardOp hf (RealPicardBase.const hf.b_pos.le))
              ≤ picardRadius a b M * L * dist y (RealPicardBase.const hf.b_pos.le) :=
            dist_realPicardOp_le hf y _
          _ = picardRadius a b M * 0 * dist y (RealPicardBase.const hf.b_pos.le) :=
            congrArg
              (fun r ↦ picardRadius a b M * r * dist y (RealPicardBase.const hf.b_pos.le))
              hL0.symm
          _ = 0 := by ring
      exact dist_le_zero.mp hdist
    have hfix : Function.IsFixedPt (realPicardOp hf) y_inf := hconst_op y_inf
    have hmem : y_inf ∈ ⋂ j, realJetSubspace hf j := by
      rw [Set.mem_iInter]
      intro j
      cases j with
      | zero => exact Set.mem_univ _
      | succ j =>
        refine ⟨0, ?_⟩
        rintro _ ⟨t, rfl⟩
        dsimp only
        rw [hfix.eq, sub_self, norm_zero, zero_div]
    refine ⟨y_inf, ⟨hfix, hmem⟩, ?_⟩
    rintro z ⟨hz, -⟩
    rw [← hz.eq, hconst_op z]
  · let hC := realPicard_isChainContraction hf hLpos
    refine ⟨hC.fixedPt, ⟨hC.isFixedPt_fixedPt, Set.mem_iInter.mpr hC.fixedPt_mem_space⟩, ?_⟩
    rintro z ⟨hz, -⟩
    exact hC.eq_fixedPt_of_isFixedPt hz

/-- The unique Picard fixed point `y^∞ ∈ RealPicardBase t₀ y₀ a b M`. -/
noncomputable def realPicardSolution (hf : RealPicardHyp f t₀ y₀ a b L M) :
    RealPicardBase t₀ y₀ a b M :=
  (realPicard_existsUnique_fixedPt hf).choose

/-- Fixed-point and jet-regularity specification of `realPicardSolution hf`. -/
theorem realPicardSolution_spec (hf : RealPicardHyp f t₀ y₀ a b L M) :
    Function.IsFixedPt (realPicardOp hf) (realPicardSolution hf) ∧
      realPicardSolution hf ∈ ⋂ j, realJetSubspace hf j :=
  (realPicard_existsUnique_fixedPt hf).choose_spec.1

private lemma eq_realPicardSolution_of_isFixedPt_aux
    [Nonempty (RealPicardBase t₀ y₀ a b M)]
    (hf : RealPicardHyp f t₀ y₀ a b L M) (hLpos : 0 < L) :
    (realPicard_isChainContraction hf hLpos).fixedPt = realPicardSolution hf := by
  exact (realPicard_existsUnique_fixedPt hf).unique
    ⟨(realPicard_isChainContraction hf hLpos).isFixedPt_fixedPt,
      Set.mem_iInter.mpr (realPicard_isChainContraction hf hLpos).fixedPt_mem_space⟩
    (realPicardSolution_spec hf)

/-- Uniqueness of `realPicardSolution hf` among all fixed points of `realPicardOp hf`. -/
theorem eq_realPicardSolution_of_isFixedPt (hf : RealPicardHyp f t₀ y₀ a b L M)
    {y : RealPicardBase t₀ y₀ a b M} (hy : Function.IsFixedPt (realPicardOp hf) y) :
    y = realPicardSolution hf := by
  have : Nonempty (RealPicardBase t₀ y₀ a b M) := ⟨RealPicardBase.const hf.b_pos.le⟩
  rcases eq_or_lt_of_le hf.L_nonneg with hL0 | hLpos
  · have hdist : dist y (realPicardSolution hf) ≤ 0 := by
      calc
        dist y (realPicardSolution hf)
            = dist (realPicardOp hf y) (realPicardOp hf (realPicardSolution hf)) := by
          rw [hy.eq, (realPicardSolution_spec hf).1.eq]
        _ ≤ picardRadius a b M * L * dist y (realPicardSolution hf) :=
          dist_realPicardOp_le hf _ _
        _ = picardRadius a b M * 0 * dist y (realPicardSolution hf) :=
          congrArg (fun r ↦ picardRadius a b M * r * dist y (realPicardSolution hf)) hL0.symm
        _ = 0 := by ring
    exact dist_le_zero.mp hdist
  · exact ((realPicard_isChainContraction hf hLpos).eq_fixedPt_of_isFixedPt hy).trans
      (eq_realPicardSolution_of_isFixedPt_aux hf hLpos)

/-- **Real Picard-Lindelöf Theorem — Cauchy Problem & Uniqueness** (Section 3.1,
`\label{Cauchy problem}`, lines 223–240): extending `realPicardSolution hf` to `ℝ` via
`realIntervalProj` produces a `C^1` curve on `[t₀ - α, t₀ + α]` solving `y(t₀) = y₀` and
`y'(t) = f(t, y(t))` (both inside `(t₀ - α, t₀ + α)` and within `[t₀ - α, t₀ + α]`), and any
other continuous solution on `[t₀ - α, t₀ + α]` differentiable on `(t₀ - α, t₀ + α)` and remaining
in `closedBall y₀ b` coincides with it. -/
theorem realPicardSolution_solves_cauchyProblem (hf : RealPicardHyp f t₀ y₀ a b L M) :
    let α := picardRadius a b M
    let I := Set.Icc (t₀ - α) (t₀ + α)
    let yExt : ℝ → E := fun t ↦
      realPicardSolution hf (realIntervalProj t₀ α hf.picardRadius_pos t)
    yExt t₀ = y₀ ∧
      (∀ t ∈ I, ‖yExt t - y₀‖ ≤ b) ∧
      (∀ t ∈ Set.Ioo (t₀ - α) (t₀ + α), HasDerivAt yExt (f t (yExt t)) t) ∧
      (∀ t ∈ I, HasDerivWithinAt yExt (f t (yExt t)) I t) ∧
      ContDiffOn ℝ 1 yExt I ∧
      (∀ z : ℝ → E, ContinuousOn z I → z t₀ = y₀ → (∀ t ∈ I, ‖z t - y₀‖ ≤ b) →
        (∀ t ∈ Set.Ioo (t₀ - α) (t₀ + α), HasDerivAt z (f t (z t)) t) →
        ∀ t ∈ I, z t = yExt t) := by
  dsimp only
  set α := picardRadius a b M
  set I := Set.Icc (t₀ - α) (t₀ + α)
  set proj := realIntervalProj t₀ α hf.picardRadius_pos
  set ySol := realPicardSolution hf
  set yExt : ℝ → E := fun t ↦ ySol (proj t)
  have ht₀_mem : t₀ ∈ I := ⟨by linarith [hf.picardRadius_pos], by linarith [hf.picardRadius_pos]⟩
  have hproj_mem : ∀ {t : ℝ} (ht : t ∈ I), proj t = ⟨t, ht⟩ := fun ht ↦
    Subtype.ext (congrArg Subtype.val (Set.projIcc_of_mem (by linarith [hf.picardRadius_pos]) ht))
  have hfix := (realPicardSolution_spec hf).1
  have hy₀ : yExt t₀ = y₀ := ySol.at_t₀ (proj t₀) (congrArg Subtype.val (hproj_mem ht₀_mem))
  have hball : ∀ t ∈ I, ‖yExt t - y₀‖ ≤ b := fun t _ ↦ ySol.mem_closedBall (proj t)
  let G : ℝ → E := fun s ↦ f (proj s).1 (ySol (proj s))
  have hG_cont : Continuous G := continuous_realPicardIntegrand hf ySol
  have hint_deriv : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ y₀ + ∫ s in t₀..r, G s) (G t) t := by
    intro t
    exact (intervalIntegral.integral_hasDerivAt_right (hG_cont.intervalIntegrable t₀ t)
      (hG_cont.stronglyMeasurableAtFilter _ _) hG_cont.continuousAt).const_add y₀
  have hyExt_eq_int : ∀ t ∈ I, yExt t = y₀ + ∫ s in t₀..t, G s := by
    intro t ht
    have h1 : yExt t = (realPicardOp hf ySol) (proj t) := by
      dsimp [yExt]; rw [hfix.eq]
    rw [h1, realPicardOp_apply_proj, hproj_mem ht]
  have hderiv_within : ∀ t ∈ I, HasDerivWithinAt yExt (f t (yExt t)) I t := by
    intro t ht
    have hG_at : G t = f t (yExt t) := by
      dsimp [G, yExt]; rw [hproj_mem ht]
    rw [← hG_at]
    exact ((hint_deriv t).hasDerivWithinAt).congr (fun s hs ↦ hyExt_eq_int s hs)
      (hyExt_eq_int t ht)
  have hderiv_open : ∀ t ∈ Set.Ioo (t₀ - α) (t₀ + α), HasDerivAt yExt (f t (yExt t)) t := by
    intro t ht
    have htI : t ∈ I := Set.Ioo_subset_Icc_self ht
    exact (hderiv_within t htI).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have huniq_diff : UniqueDiffOn ℝ I :=
    uniqueDiffOn_Icc (by linarith [hf.picardRadius_pos])
  have hcontDiff : ContDiffOn ℝ 1 yExt I := by
    rw [contDiffOn_one_iff_derivWithin huniq_diff]
    refine ⟨fun t ht ↦ (hderiv_within t ht).differentiableWithinAt, ?_⟩
    have hderiv_eq : Set.EqOn (derivWithin yExt I) G I := fun t ht ↦ by
      rw [(hderiv_within t ht).derivWithin (huniq_diff t ht)]
      dsimp [G, yExt]; rw [hproj_mem ht]
    exact hG_cont.continuousOn.congr hderiv_eq
  refine ⟨hy₀, hball, hderiv_open, hderiv_within, hcontDiff, ?_⟩
  intro z hz_cont hz₀ hz_ball hz_ode
  let zCurve : RealPicardBase t₀ y₀ a b M :=
    { toFun := ⟨fun t : I ↦ z t.1,
        continuousOn_univ.mp
          (hz_cont.comp continuous_subtype_val.continuousOn fun t _ ↦ t.2)⟩
      at_t₀ := fun t ht ↦ by
        change z t.1 = y₀
        rw [ht]
        exact hz₀
      mem_closedBall := fun t ↦ hz_ball t.1 t.2 }
  have hz_fix : Function.IsFixedPt (realPicardOp hf) zCurve := by
    ext t
    rw [realPicardOp_apply]
    have hcongr : (∫ s in t₀..t.1, f s (zCurve (proj s))) = ∫ s in t₀..t.1, f s (z s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hval := realIntervalProj_coe_of_mem_uIcc hf.picardRadius_pos t.2 hs
      change f s (z (proj s).1) = f s (z s)
      rw [hval]
    rw [hcongr]
    have hint_z : ∀ u v : ℝ,
        IntervalIntegrable (fun s ↦ f (proj s).1 (zCurve (proj s))) MeasureTheory.volume u v :=
      fun u v ↦ (continuous_realPicardIntegrand hf zCurve).intervalIntegrable u v
    have hint_eq : (∫ s in t₀..t.1, f s (z s)) = z t.1 - z t₀ := by
      rcases le_total t₀ t.1 with ht | ht
      · refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
          (hz_cont.mono (Set.Icc_subset_Icc ht₀_mem.1 t.2.2))
          (fun s hs ↦ hz_ode s ⟨by linarith [ht₀_mem.1, hs.1], by linarith [t.2.2, hs.2]⟩) ?_
        refine (hint_z t₀ t.1).congr fun s hs ↦ ?_
        rw [Set.uIoc_of_le ht] at hs
        have hs_uIcc : s ∈ Set.uIcc t₀ t.1 := by
          rw [Set.uIcc_of_le ht]
          exact Set.Ioc_subset_Icc_self hs
        have hval := realIntervalProj_coe_of_mem_uIcc hf.picardRadius_pos t.2 hs_uIcc
        change f (proj s).1 (z (proj s).1) = f s (z s)
        rw [hval]
      · rw [intervalIntegral.integral_symm]
        have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
          (hz_cont.mono (Set.Icc_subset_Icc t.2.1 ht₀_mem.2))
          (fun s hs ↦ hz_ode s ⟨by linarith [t.2.1, hs.1], by linarith [ht₀_mem.2, hs.2]⟩) ?_
        · rw [h1]; abel
        · refine (hint_z t.1 t₀).congr fun s hs ↦ ?_
          rw [Set.uIoc_of_le ht] at hs
          have hs_uIcc : s ∈ Set.uIcc t₀ t.1 := by
            rw [Set.uIcc_comm, Set.uIcc_of_le ht]
            exact Set.Ioc_subset_Icc_self hs
          have hval := realIntervalProj_coe_of_mem_uIcc hf.picardRadius_pos t.2 hs_uIcc
          change f (proj s).1 (z (proj s).1) = f s (z s)
          rw [hval]
    rw [hint_eq, hz₀]
    change y₀ + (z t.1 - y₀) = z t.1
    abel
  have hz_eq := eq_realPicardSolution_of_isFixedPt hf hz_fix
  intro t ht
  have h1 : zCurve (proj t) = ySol (proj t) :=
    congrFun (congrArg (fun c : RealPicardBase t₀ y₀ a b M ↦ (c : _ → E)) hz_eq) (proj t)
  have h2 : z (proj t).1 = ySol (proj t) := h1
  simpa only [hproj_mem ht] using h2

/-- **Real Picard-Lindelöf Theorem — Uniform Convergence of Iterates** (Section 3.1 / 3.5,
lines 236–239 and 336): for every initial curve `y : RealPicardBase t₀ y₀ a b M`, the Picard
iterates `(realPicardOp hf)^[n] y` converge uniformly to `realPicardSolution hf`. -/
theorem realPicard_tendsto_iterate (hf : RealPicardHyp f t₀ y₀ a b L M)
    (y : RealPicardBase t₀ y₀ a b M) :
    Filter.Tendsto (fun n ↦ (realPicardOp hf)^[n] y)
      Filter.atTop (nhds (realPicardSolution hf)) := by
  have : Nonempty (RealPicardBase t₀ y₀ a b M) := ⟨RealPicardBase.const hf.b_pos.le⟩
  rcases eq_or_lt_of_le hf.L_nonneg with hL0 | hLpos
  · have hconst_op : ∀ w : RealPicardBase t₀ y₀ a b M,
        realPicardOp hf w = realPicardSolution hf := by
      intro w
      have hdist : dist (realPicardOp hf w) (realPicardSolution hf) ≤ 0 := by
        calc
          dist (realPicardOp hf w) (realPicardSolution hf)
              = dist (realPicardOp hf w) (realPicardOp hf (realPicardSolution hf)) := by
            rw [(realPicardSolution_spec hf).1.eq]
          _ ≤ picardRadius a b M * L * dist w (realPicardSolution hf) :=
            dist_realPicardOp_le hf _ _
          _ = picardRadius a b M * 0 * dist w (realPicardSolution hf) :=
            congrArg (fun r ↦ picardRadius a b M * r * dist w (realPicardSolution hf)) hL0.symm
          _ = 0 := by ring
      exact dist_le_zero.mp hdist
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨1, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 1 + m = m + 1 by omega, Function.iterate_succ_apply', hconst_op, dist_self]
    exact hε
  · let hC := realPicard_isChainContraction hf hLpos
    have hfix_eq : hC.fixedPt = realPicardSolution hf :=
      eq_realPicardSolution_of_isFixedPt_aux hf hLpos
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((@Metric.tendsto_nhds _ _
        (Metric.instMetricSpaceElemSpace (realPicardChain hf) 0).toPseudoMetricSpace _).mp
        (hC.tendsto_iteratePt y 0) ε hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 := hN n hn
    change realJetDist t₀ y₀ a b M 0 ((realPicardOp hf)^[n + 0] y) hC.fixedPt < ε at h1
    rw [realJetDist_zero_eq_dist hf.picardRadius_pos, Nat.add_zero, hfix_eq] at h1
    exact h1

/-- **Real Picard-Lindelöf Theorem — Factorial Convergence Rate** (Section 3.1 / 3.5, lines 239
and 341): for every initial curve `y : RealPicardBase t₀ y₀ a b M` and every `n : ℕ`,
`dist (realPicardSolution hf) ((realPicardOp hf)^[n] y) ≤
exp(α L) * ((α L)^n / n!) * dist (P y) y`. -/
theorem realPicard_factorial_rate_le (hf : RealPicardHyp f t₀ y₀ a b L M)
    (y : RealPicardBase t₀ y₀ a b M) (n : ℕ) :
    dist (realPicardSolution hf) ((realPicardOp hf)^[n] y) ≤
      Real.exp (picardRadius a b M * L) *
        ((picardRadius a b M * L) ^ n / (n.factorial : ℝ)) *
        dist (realPicardOp hf y) y := by
  have : Nonempty (RealPicardBase t₀ y₀ a b M) := ⟨RealPicardBase.const hf.b_pos.le⟩
  rcases eq_or_lt_of_le hf.L_nonneg with hL0 | hLpos
  · have hconst_op : ∀ w : RealPicardBase t₀ y₀ a b M,
        realPicardOp hf w = realPicardSolution hf := by
      intro w
      have hdist : dist (realPicardOp hf w) (realPicardSolution hf) ≤ 0 := by
        calc
          dist (realPicardOp hf w) (realPicardSolution hf)
              = dist (realPicardOp hf w) (realPicardOp hf (realPicardSolution hf)) := by
            rw [(realPicardSolution_spec hf).1.eq]
          _ ≤ picardRadius a b M * L * dist w (realPicardSolution hf) :=
            dist_realPicardOp_le hf _ _
          _ = picardRadius a b M * 0 * dist w (realPicardSolution hf) :=
            congrArg (fun r ↦ picardRadius a b M * r * dist w (realPicardSolution hf)) hL0.symm
          _ = 0 := by ring
      exact dist_le_zero.mp hdist
    cases n with
    | zero =>
      have hexp : Real.exp (picardRadius a b M * L) *
          ((picardRadius a b M * L) ^ 0 / ((0 : ℕ).factorial : ℝ)) = 1 := by
        rw [← hL0]; simp
      rw [hexp, one_mul, Function.iterate_zero_apply, ← hconst_op y]
    | succ n =>
      rw [Function.iterate_succ_apply', hconst_op, dist_self]
      have hfac : 0 ≤ (picardRadius a b M * L) ^ (n + 1) / ((n + 1).factorial : ℝ) :=
        div_nonneg (pow_nonneg (mul_nonneg hf.picardRadius_pos.le hf.L_nonneg) _)
          (Nat.cast_nonneg _)
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hfac) dist_nonneg
  · let hC := realPicard_isChainContraction hf hLpos
    have hfix_eq : hC.fixedPt = realPicardSolution hf :=
      eq_realPicardSolution_of_isFixedPt_aux hf hLpos
    have hrate := hC.dist_fixedPt_iterate_factorial_le (fun _ ↦ rfl)
      (fun j ↦ by simp only [Nat.cast_add, Nat.cast_one])
      hf.picardRadius_pos hf.L_nonneg y n
    change realJetDist t₀ y₀ a b M 0 hC.fixedPt ((realPicardOp hf)^[n] y) ≤
      Real.exp (picardRadius a b M * L) *
        ((picardRadius a b M * L) ^ n / (n.factorial : ℝ)) *
        realJetDist t₀ y₀ a b M 0 ((realPicardOp hf)^[1] y) ((realPicardOp hf)^[0] y) at hrate
    rw [realJetDist_zero_eq_dist hf.picardRadius_pos,
      realJetDist_zero_eq_dist hf.picardRadius_pos, hfix_eq] at hrate
    simpa only [Function.iterate_one, Function.iterate_zero_apply] using hrate

/-- Corollary starting from the constant curve `y^0(t) ≡ y₀`: since `dist (P y^0) y^0 ≤ α * M`,
the `n`-th Picard iterate satisfies
`dist y^∞ ((P^[n]) y^0) ≤ exp(α L) * ((α L)^n / n!) * (α * M)`. -/
theorem realPicard_const_factorial_rate_le (hf : RealPicardHyp f t₀ y₀ a b L M) (n : ℕ) :
    dist (realPicardSolution hf) ((realPicardOp hf)^[n] (RealPicardBase.const hf.b_pos.le)) ≤
      Real.exp (picardRadius a b M * L) *
        ((picardRadius a b M * L) ^ n / (n.factorial : ℝ)) *
        (picardRadius a b M * M) := by
  have h1 := realPicard_factorial_rate_le hf (RealPicardBase.const hf.b_pos.le) n
  have h0 : dist (realPicardOp hf (RealPicardBase.const hf.b_pos.le))
      (RealPicardBase.const hf.b_pos.le) ≤ picardRadius a b M * M := by
    refine RealPicardBase.dist_le_of_forall
      (mul_nonneg hf.picardRadius_pos.le hf.M_pos.le) fun t ↦ ?_
    rw [RealPicardBase.const_apply]
    exact norm_realPicardOp_sub_y₀_le_radius_mul hf _ t
  have hfac : 0 ≤ (picardRadius a b M * L) ^ n / (n.factorial : ℝ) :=
    div_nonneg (pow_nonneg (mul_nonneg hf.picardRadius_pos.le hf.L_nonneg) _)
      (Nat.cast_nonneg _)
  exact h1.trans (mul_le_mul_of_nonneg_left h0
    (mul_nonneg (Real.exp_pos _).le hfac))

/-- Concrete Euclidean specialization of the real Picard-Lindelöf Theorem on
`EuclideanSpace ℝ (Fin d)` equipped with its standard `ℓ²` norm `‖v‖ = √(∑ i, v_i ^ 2)`
(Section 3.1, Theorem 1, lines 204 and 233–240), bundling fixed-point existence, solvability and
uniqueness for the Cauchy problem, uniform convergence of Picard iterates, and the factorial
convergence rate. -/
theorem realPicard_euclidean {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {t₀ : ℝ} {y₀ : EuclideanSpace ℝ (Fin d)} {a b L M : ℝ}
    (hf : RealPicardHyp f t₀ y₀ a b L M)
    (y : RealPicardBase t₀ y₀ a b M) (n : ℕ) :
    let α := picardRadius a b M
    let I := Set.Icc (t₀ - α) (t₀ + α)
    let yExt : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦
      realPicardSolution hf (realIntervalProj t₀ α hf.picardRadius_pos t)
    Function.IsFixedPt (realPicardOp hf) (realPicardSolution hf) ∧
      (yExt t₀ = y₀ ∧
        (∀ t ∈ I, ‖yExt t - y₀‖ ≤ b) ∧
        (∀ t ∈ Set.Ioo (t₀ - α) (t₀ + α), HasDerivAt yExt (f t (yExt t)) t) ∧
        (∀ t ∈ I, HasDerivWithinAt yExt (f t (yExt t)) I t) ∧
        ContDiffOn ℝ 1 yExt I ∧
        (∀ z : ℝ → EuclideanSpace ℝ (Fin d), ContinuousOn z I → z t₀ = y₀ →
          (∀ t ∈ I, ‖z t - y₀‖ ≤ b) →
          (∀ t ∈ Set.Ioo (t₀ - α) (t₀ + α), HasDerivAt z (f t (z t)) t) →
          ∀ t ∈ I, z t = yExt t)) ∧
      Filter.Tendsto (fun m ↦ (realPicardOp hf)^[m] y)
        Filter.atTop (nhds (realPicardSolution hf)) ∧
      dist (realPicardSolution hf) ((realPicardOp hf)^[n] y) ≤
        Real.exp (picardRadius a b M * L) *
          ((picardRadius a b M * L) ^ n / (n.factorial : ℝ)) *
          dist (realPicardOp hf y) y :=
  ⟨(realPicardSolution_spec hf).1, realPicardSolution_solves_cauchyProblem hf,
    realPicard_tendsto_iterate hf y, realPicard_factorial_rate_le hf y n⟩

/-- Unconditional non-degenerate joint-hypothesis witness for the real Picard-Lindelöf setup on
`EuclideanSpace ℝ (Fin 2)` with strictly positive Lipschitz constant `L = 1 / 2` and bound
`M = 1`, non-zero initial state `y₀`, and non-trivial right-hand side `f(t, y) = (1 / 2) • y`. -/
theorem realPicard_nondegenerate_witness :
    let y₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 2, 0]
    let f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ y ↦ (1 / 2 : ℝ) • y
    Nonempty (RealPicardHyp f 0 y₀ 1 1 (1 / 2) 1) ∧
      Nonempty (RealPicardBase 0 y₀ 1 1 1) := by
  dsimp only
  let y₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 2, 0]
  have hy₀_norm : ‖y₀‖ ≤ 1 / 2 := by
    have hsq : ‖y₀‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [y₀, Fin.sum_univ_two]
    nlinarith [norm_nonneg y₀]
  refine ⟨⟨{ a_pos := by norm_num
             b_pos := by norm_num
             L_nonneg := by norm_num
             M_pos := by norm_num
             continuousOn :=
               ((continuous_const (y := (1 / 2 : ℝ))).smul continuous_snd).continuousOn
             lipschitzOn := fun _ _ y₁ _ y₂ _ ↦ by
               rw [← smul_sub, norm_smul, Real.norm_eq_abs,
                 abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
             norm_le := fun _ _ y hy ↦ by
               rw [Metric.mem_closedBall, dist_eq_norm] at hy
               have hy_norm : ‖y‖ ≤ 2 := by
                 calc
                   ‖y‖ = ‖(y - y₀) + y₀‖ := by abel_nf
                   _ ≤ ‖y - y₀‖ + ‖y₀‖ := norm_add_le _ _
                   _ ≤ 1 + 1 / 2 := add_le_add hy hy₀_norm
                   _ ≤ 2 := by norm_num
               rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
               linarith }⟩, ⟨RealPicardBase.const (by norm_num)⟩⟩

end RealPicardLindelofTheorem

section Section31Erratum

/-- Counterexample to replacing `dist (P y) y` by `M` in the convergence estimate for arbitrary
initial curves `y ∈ H_0` (Section 3.1, line 239, and Section 3.5, line 341): with `t₀ = 0`,
`y₀ = 0`, `a = 1`, `b = 1`, `L = 1 / 10`, `M = 1 / 100`, `f(t, y) = y / 100`, and
`y(t) = -t ∈ H_0`, the unique solution is `y^∞ = 0`, while at `n = 1` we have
`exp(α L) * ((α L)^1 / 1!) * M < dist y^∞ (P y)`. -/
theorem realPicard_rate_M_counterexample :
    let f : ℝ → ℝ → ℝ := fun _ y ↦ y / 100
    ∃ (hf : RealPicardHyp f 0 (0 : ℝ) 1 1 (1 / 10) (1 / 100))
      (y : RealPicardBase 0 (0 : ℝ) 1 1 (1 / 100)),
      Real.exp (picardRadius 1 1 (1 / 100) * (1 / 10)) *
        ((picardRadius 1 1 (1 / 100) * (1 / 10)) ^ 1 / ((1 : ℕ).factorial : ℝ)) *
        (1 / 100 : ℝ) <
        dist (realPicardSolution hf) ((realPicardOp hf)^[1] y) := by
  dsimp only
  have hrad : picardRadius 1 1 (1 / 100) = 1 := by simp [picardRadius_def]
  have hexp_upper : Real.exp (1 / 10 : ℝ) ≤ 112 / 100 := by
    have hb := Real.exp_bound (x := (1 / 10 : ℝ)) (by norm_num) (n := 2) (by omega)
    rw [abs_le] at hb
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    linarith [hb.2]
  have hf : RealPicardHyp (fun _ (y : ℝ) ↦ y / 100) 0 0 1 1 (1 / 10) (1 / 100) :=
    { a_pos := by norm_num
      b_pos := by norm_num
      L_nonneg := by norm_num
      M_pos := by norm_num
      continuousOn := (continuous_snd.div_const 100).continuousOn
      lipschitzOn := fun _ _ y₁ _ y₂ _ ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        have hsub : y₁ / 100 - y₂ / 100 = (1 / 100) * (y₁ - y₂) := by ring
        have habs : |(1 / 100 : ℝ) * (y₁ - y₂)| = (1 / 100) * |y₁ - y₂| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)]
        rw [hsub, habs]
        nlinarith [abs_nonneg (y₁ - y₂)]
      norm_le := fun _ _ y hy ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hy
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 100)]
        linarith }
  let y : RealPicardBase 0 (0 : ℝ) 1 1 (1 / 100) :=
    { toFun := ⟨fun t ↦ -t.1, continuous_subtype_val.neg⟩
      at_t₀ := fun t ht ↦ by
        change -t.1 = 0
        rw [ht, neg_zero]
      mem_closedBall := fun t ↦ by
        have ht : t.1 ∈ Set.Icc (-1 : ℝ) 1 :=
          ⟨by linarith [t.2.1, hrad], by linarith [t.2.2, hrad]⟩
        change ‖-t.1 - 0‖ ≤ 1
        rw [sub_zero, Real.norm_eq_abs, abs_neg, abs_le]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩ }
  have hsol_eq : realPicardSolution hf = RealPicardBase.const (by norm_num) := by
    symm
    refine eq_realPicardSolution_of_isFixedPt hf ?_
    ext t
    rw [realPicardOp_apply]
    have hcongr : (∫ s in (0 : ℝ)..t.1,
          ((RealPicardBase.const (t₀ := (0 : ℝ)) (y₀ := (0 : ℝ)) (a := 1) (b := 1)
            (M := 1 / 100) (by norm_num))
            (realIntervalProj 0 (picardRadius 1 1 (1 / 100)) hf.picardRadius_pos s) / 100)) =
        ∫ _ in (0 : ℝ)..t.1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [RealPicardBase.const_apply, zero_div]
    rw [hcongr, intervalIntegral.integral_zero, add_zero, RealPicardBase.const_apply]
  have h1_mem : (1 : ℝ) ∈ Set.Icc ((0 : ℝ) - picardRadius 1 1 (1 / 100))
      (0 + picardRadius 1 1 (1 / 100)) :=
    ⟨by linarith, by linarith⟩
  have hPy_one : ((realPicardOp hf)^[1] y) ⟨1, h1_mem⟩ = -(1 / 200 : ℝ) := by
    rw [Function.iterate_one, realPicardOp_apply]
    have hcongr : (∫ s in (0 : ℝ)..(1 : ℝ),
          y (realIntervalProj 0 (picardRadius 1 1 (1 / 100)) hf.picardRadius_pos s) / 100) =
        ∫ s in (0 : ℝ)..(1 : ℝ), -(s / 100) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hval := realIntervalProj_coe_of_mem_uIcc hf.picardRadius_pos h1_mem hs
      have hy_val : y (realIntervalProj 0 (picardRadius 1 1 (1 / 100)) hf.picardRadius_pos s) =
          -(realIntervalProj 0 (picardRadius 1 1 (1 / 100)) hf.picardRadius_pos s).1 := rfl
      rw [hy_val, hval]; ring
    rw [hcongr]
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun r : ℝ ↦ -(r ^ 2 / 200)) (-(s / 100)) s := by
      intro s _
      have h1 := (hasDerivAt_const s (0 : ℝ)).sub ((hasDerivAt_pow 2 s).const_mul ((200 : ℝ)⁻¹))
      convert h1 using 1
      · ext r; simp [div_eq_mul_inv, mul_comm]
      · norm_num; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_id.div_const 100).neg.intervalIntegrable 0 1)
    rw [hftc]; norm_num
  have hdist_ge : (1 / 200 : ℝ) ≤ dist (realPicardSolution hf) ((realPicardOp hf)^[1] y) := by
    have h1 := (realPicardSolution hf).norm_sub_le_dist ((realPicardOp hf)^[1] y) ⟨1, h1_mem⟩
    rw [hsol_eq, RealPicardBase.const_apply, hPy_one, zero_sub, norm_neg, norm_neg,
      Real.norm_eq_abs] at h1
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 200)] at h1
    rwa [← hsol_eq] at h1
  refine ⟨hf, y, ?_⟩
  rw [hrad]
  norm_num [Nat.factorial] at *
  linarith

end Section31Erratum

section Section33Erratum

private lemma abs_t_mul_sin_log_le (t : ℝ) :
    |if t = 0 then (0 : ℝ) else t * Real.sin (Real.log |t|)| ≤ |t| := by
  by_cases ht : t = 0
  · simp [ht]
  · simp only [ht, ↓reduceIte, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg t) (Real.abs_sin_le_one _)

private lemma continuous_t_mul_sin_log :
    Continuous (fun t : ℝ ↦ if t = 0 then (0 : ℝ) else t * Real.sin (Real.log |t|)) := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst ht
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun s hs ↦ ?_⟩
    simp only [↓reduceIte, Real.dist_eq, sub_zero] at hs ⊢
    exact (abs_t_mul_sin_log_le s).trans_lt hs
  · have hcont : ContinuousAt (fun s : ℝ ↦ s * Real.sin (Real.log |s|)) t :=
      continuousAt_id.mul
        (Real.continuous_sin.continuousAt.comp
          ((Real.continuousAt_log (abs_ne_zero.mpr ht)).comp continuous_abs.continuousAt))
    refine hcont.congr ?_
    filter_upwards [eventually_ne_nhds ht] with s hs
    exact (ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hs).symm

/-- Counterexample to Section 3.3, Remark 9 (`Picard-301225.tex`, lines 293–299): for
`f(t, y) = 1`, `t₀ = 0`, `y₀ = 0`, `a = b = 1`, `L = 0`, `M = 1`, both `y₀(t) ≡ 0` and
`y₁(t) = t * sin(log |t|)` (extended by `0` at `t = 0`) belong to `H_1`, yet the quotient
`(y₁(t) - y₀(t)) / t = sin(log |t|)` oscillates between `0` and `-1` along
`t_k = exp(-2π k)` and `s_k = exp(-(2π k + π / 2))` as `k → ∞` and therefore admits no
continuous extension to `[-1, 1]`. -/
theorem realJet_quotient_not_continuous_counterexample :
    let f : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let y₀_curve : RealPicardBase (0 : ℝ) (0 : ℝ) 1 1 1 := RealPicardBase.const (by norm_num)
    ∃ (hf : RealPicardHyp f (0 : ℝ) (0 : ℝ) 1 1 0 1)
      (y : RealPicardBase (0 : ℝ) (0 : ℝ) 1 1 1),
      y₀_curve ∈ realJetSubspace hf 1 ∧ y ∈ realJetSubspace hf 1 ∧
        ¬ ∃ u : C(Set.Icc ((0 : ℝ) - picardRadius 1 1 1) (0 + picardRadius 1 1 1), ℝ),
          ∀ t : OffCenterReal 0 (picardRadius 1 1 1),
            u t.1 = (y t.1 - y₀_curve t.1) / (t.1.1 - 0) ^ 1 := by
  dsimp only
  have hrad : picardRadius 1 1 1 = 1 := by simp [picardRadius_def]
  have hf : RealPicardHyp (fun _ (_ : ℝ) ↦ (1 : ℝ)) 0 0 1 1 0 1 :=
    { a_pos := by norm_num
      b_pos := by norm_num
      L_nonneg := by norm_num
      M_pos := by norm_num
      continuousOn := continuous_const.continuousOn
      lipschitzOn := fun _ _ _ _ _ _ ↦ by simp
      norm_le := fun _ _ _ _ ↦ by norm_num }
  let y : RealPicardBase (0 : ℝ) (0 : ℝ) 1 1 1 :=
    { toFun := ⟨fun t ↦ if t.1 = 0 then (0 : ℝ) else t.1 * Real.sin (Real.log |t.1|),
        continuous_t_mul_sin_log.comp continuous_subtype_val⟩
      at_t₀ := fun t ht ↦ ite_eq_left_iff.mpr fun h0 ↦ absurd ht h0
      mem_closedBall := fun t ↦ by
        have ht : t.1 ∈ Set.Icc (-1 : ℝ) 1 :=
          ⟨by linarith [t.2.1, hrad], by linarith [t.2.2, hrad]⟩
        change ‖(if t.1 = 0 then (0 : ℝ) else t.1 * Real.sin (Real.log |t.1|)) - 0‖ ≤ 1
        rw [sub_zero, Real.norm_eq_abs]
        exact (abs_t_mul_sin_log_le t.1).trans (abs_le.mpr ⟨ht.1, ht.2⟩) }
  have hy₀_mem :
      (RealPicardBase.const (t₀ := (0 : ℝ)) (y₀ := (0 : ℝ)) (a := 1) (b := 1) (M := 1)
        (by norm_num)) ∈ realJetSubspace hf 1 := by
    refine ⟨1, ?_⟩
    rintro _ ⟨t, rfl⟩
    dsimp only
    have hPy₀ : realPicardOp hf
        (RealPicardBase.const (t₀ := (0 : ℝ)) (y₀ := (0 : ℝ)) (a := 1) (b := 1) (M := 1)
          (by norm_num)) t.1 = t.1.1 := by
      rw [realPicardOp_apply, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero,
        zero_add]
    rw [hPy₀, RealPicardBase.const_apply, sub_zero, pow_one, Real.norm_eq_abs,
      div_self (abs_ne_zero.mpr t.2)]
  have hy_mem : y ∈ realJetSubspace hf 1 := by
    refine ⟨2, ?_⟩
    rintro _ ⟨t, rfl⟩
    dsimp only
    have hPy : realPicardOp hf y t.1 = t.1.1 := by
      rw [realPicardOp_apply, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero,
        zero_add]
    have hy_t : y t.1 = t.1.1 * Real.sin (Real.log |t.1.1|) :=
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 t.2
    rw [hPy, hy_t, sub_zero, pow_one, Real.norm_eq_abs]
    have hfac : t.1.1 - t.1.1 * Real.sin (Real.log |t.1.1|) =
        t.1.1 * (1 - Real.sin (Real.log |t.1.1|)) := by ring
    rw [hfac, abs_mul, mul_div_cancel_left₀ _ (abs_ne_zero.mpr t.2)]
    have habs_sin : |Real.sin (Real.log |t.1.1|)| ≤ 1 := Real.abs_sin_le_one _
    have habs_sub : |1 - Real.sin (Real.log |t.1.1|)| ≤ |(1 : ℝ)| + |Real.sin (Real.log |t.1.1|)| :=
      abs_sub _ _
    rw [abs_one] at habs_sub
    linarith
  refine ⟨hf, y, hy₀_mem, hy_mem, ?_⟩
  rintro ⟨u, hu⟩
  let I := Set.Icc ((0 : ℝ) - picardRadius 1 1 1) (0 + picardRadius 1 1 1)
  let z₀ : I := ⟨0, ⟨by linarith, by linarith⟩⟩
  let tSeq : ℕ → ℝ := fun k ↦ Real.exp (-((k : ℝ) * (2 * Real.pi)))
  have ht_pos : ∀ k : ℕ, 0 < tSeq k := fun k ↦ Real.exp_pos _
  have ht_mem : ∀ k : ℕ, tSeq k ∈ I := fun k ↦ by
    refine ⟨by linarith [ht_pos k], ?_⟩
    have hle : tSeq k ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
    linarith
  let tk : ℕ → OffCenterReal 0 (picardRadius 1 1 1) := fun k ↦
    ⟨⟨tSeq k, ht_mem k⟩, (ht_pos k).ne'⟩
  have ht_lim : Filter.Tendsto (fun k : ℕ ↦ (tk k).1) Filter.atTop (nhds z₀) := by
    rw [tendsto_subtype_rng]
    have hbot : Filter.Tendsto (fun k : ℕ ↦ -((k : ℝ) * (2 * Real.pi)))
        Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity [Real.pi_pos]))
    exact Real.tendsto_exp_atBot.comp hbot
  have hu_t : ∀ k : ℕ, u (tk k).1 = 0 := fun k ↦ by
    rw [hu (tk k), RealPicardBase.const_apply]
    change ((if tSeq k = 0 then (0 : ℝ) else tSeq k * Real.sin (Real.log |tSeq k|)) - 0) /
      (tSeq k - 0) ^ 1 = 0
    have hsin0 : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
      have h1 : ((2 * k : ℕ) : ℝ) * Real.pi = (k : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [← h1]
      exact Real.sin_nat_mul_pi (2 * k)
    rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (ht_pos k).ne'), abs_of_pos (ht_pos k),
      Real.log_exp, Real.sin_neg, hsin0, neg_zero, mul_zero, sub_zero, zero_div]
  have huz₀_zero : u z₀ = 0 :=
    tendsto_nhds_unique ((u.continuous.tendsto z₀).comp ht_lim)
      (tendsto_const_nhds.congr fun k ↦ (hu_t k).symm)
  let sSeq : ℕ → ℝ := fun k ↦ Real.exp (-((k : ℝ) * (2 * Real.pi) + Real.pi / 2))
  have hs_pos : ∀ k : ℕ, 0 < sSeq k := fun k ↦ Real.exp_pos _
  have hs_mem : ∀ k : ℕ, sSeq k ∈ I := fun k ↦ by
    refine ⟨by linarith [hs_pos k], ?_⟩
    have hle : sSeq k ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
    linarith
  let sk : ℕ → OffCenterReal 0 (picardRadius 1 1 1) := fun k ↦
    ⟨⟨sSeq k, hs_mem k⟩, (hs_pos k).ne'⟩
  have hs_lim : Filter.Tendsto (fun k : ℕ ↦ (sk k).1) Filter.atTop (nhds z₀) := by
    rw [tendsto_subtype_rng]
    have hbot : Filter.Tendsto (fun k : ℕ ↦ -((k : ℝ) * (2 * Real.pi) + Real.pi / 2))
        Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp
        ((tendsto_natCast_atTop_atTop.atTop_mul_const
          (by positivity [Real.pi_pos])).atTop_add tendsto_const_nhds)
    exact Real.tendsto_exp_atBot.comp hbot
  have hu_s : ∀ k : ℕ, u (sk k).1 = -1 := fun k ↦ by
    rw [hu (sk k), RealPicardBase.const_apply]
    change ((if sSeq k = 0 then (0 : ℝ) else sSeq k * Real.sin (Real.log |sSeq k|)) - 0) /
      (sSeq k - 0) ^ 1 = -1
    rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (hs_pos k).ne'), abs_of_pos (hs_pos k),
      Real.log_exp, Real.sin_neg, Real.sin_add_pi_div_two, Real.cos_nat_mul_two_pi,
      sub_zero, pow_one, sub_zero, mul_neg_one, neg_div, div_self (hs_pos k).ne']
  have huz₀_neg_one : u z₀ = -1 :=
    tendsto_nhds_unique ((u.continuous.tendsto z₀).comp hs_lim)
      (tendsto_const_nhds.congr fun k ↦ (hu_s k).symm)
  linarith

end Section33Erratum

end Papers.arxiv_2512_24283
