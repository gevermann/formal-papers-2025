module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Alan Frieze, Wesley Pegden,
   "Loose paths in random ordered hypergraphs", arXiv:2504.12196,
   https://arxiv.org/abs/2504.12196. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.PoissonFactorialLimit
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2504_12196.Defs
public import Papers.arxiv_2504_12196.Preliminaries
public import Papers.arxiv_2504_12196.Section3Greedy
public import Papers.arxiv_2504_12196.Section4Greedy
public import Papers.arxiv_2504_12196.SecondMoment
public import Papers.arxiv_2504_12196.UpperBounds
public import Papers.arxiv_2504_12196.Section7LogRegime
public import Papers.arxiv_2504_12196.Section8Threshold

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Main Results: Loose Paths in Random Ordered Hypergraphs

Top-level Section 1 theorems, corollaries, and remarks (`LongOrderedPaths_rev_4_1_2026.tex`,
`L207–284`) of Dudek–Frieze–Pegden (*Loose paths in random ordered hypergraphs*,
`arXiv:2504.12196`, rev. 2026-04-02), assembled from the section formalizations.

## Main declarations

- `Papers.arxiv_2504_12196.theorem_1_1` (`\label{thm:main1}`, `L213–218`):
  dense regime `p = Ω(1)` bounds on `ℓ_max`.
- `Papers.arxiv_2504_12196.corollary_1_2` (`\label{cor:main1}`, `L221–226`):
  large-`r` limit `(1/r - ε) n ≤ ℓ_max ≤ (1/r + ε) n` for constant `p > 0`.
- `Papers.arxiv_2504_12196.corollary_1_3` (`\label{cor:main2}`, `L228–233`):
  near-complete limit `ℓ_max = (1 + o(1)) n / (r - 1)` when `p = 1 - o(1)`.
- `Papers.arxiv_2504_12196.remark_trivial_upper_bound_strict` (`L235–237`):
  strict comparison `1 / (r * (r - 2 + p⁻¹)) < 1 / (r * (r - 1))` for `0 < p < 1`.
- `Papers.arxiv_2504_12196.theorem_1_4_upper_range`,
  `Papers.arxiv_2504_12196.theorem_1_4_lower_range`,
  `Papers.arxiv_2504_12196.theorem_1_4` (`\label{thm:main2}`, `L238–243`):
  optimal scaling `ℓ_max = Θ(n p^(1/(r-1)))` in both disconnected sparse regimes.
- `Papers.arxiv_2504_12196.theorem_1_5` (`\label{thm:main3}`, `L247–252`):
  intermediate regime `Ω(1/n^((r-1)/2)) = p` bounds with `(log n)^(1/(r-1))` gap.
- `Papers.arxiv_2504_12196.theorem_1_6` (`\label{thm:main4}`, `L255–265`):
  logarithmic sparse regime `1/n^(r - 1 + 1/ω) ≤ p = O((log n)^(r-1)/n^(r-1))` with `1 ≪ ω ≪ log n`.
- `Papers.arxiv_2504_12196.theorem_1_7_threshold`,
  `Papers.arxiv_2504_12196.theorem_1_7_poisson`,
  `Papers.arxiv_2504_12196.theorem_1_7` (`\label{thm:main5}`, `L267–271`):
  sharp constant-length threshold `ℓ_max = ℓ` and Poisson convergence to `Po(λ)`.
- `Papers.arxiv_2504_12196.remark_sparse_threshold_exponent` (`L273–278`):
  comparison of `1 / n^(r - 1 + 1/ω)` with `Ω(1 / n^(r - 1))` when `ω = Ω(log n)`.
- `Papers.arxiv_2504_12196.main_theorems_nonvacuous`:
  joint non-vacuity witness on concrete probability sequences `p : ℕ → unitInterval`.

## Source correspondence

- Section 1 (`LongOrderedPaths_rev_4_1_2026.tex`, `L207–284`): Theorems 1.1–1.7, Corollaries
  1.2–1.3, and accompanying remarks.

## Formalization Notes

None in Section 1 (Section 2 Lemma 2.3 errata are logged in `README.md#formalization-notes` and
formalized in
`ConnectorsAndWarnke.lean`).
-/

public section

namespace Papers.arxiv_2504_12196

open Asymptotics Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators Nat Topology unitInterval

section Section1Theorems

/-- **Theorem 1.1** (`\label{thm:main1}`, `L213–218`): for `2 ≤ r` and `p n ≥ c > 0` eventually,
for every `ε > 0`, a.a.s.
`(1 - ε) * n / (r - p - r*(1-p)^r + (p*r+1)*(1-p)^r/p^2) ≤ ℓ_max ≤
 (1 + ε) * n * (1/r + 1/(r*(r - 2 + p⁻¹)))`.
(Generalizes the paper's stated `Ω(1) = p ≤ 1 - o(1)` range by holding uniformly for all
`p n ≤ 1`, including `p = 1 - o(1)` in `corollary_1_3`.) -/
theorem theorem_1_1 {r : ℕ} (hr : 2 ≤ r) {p : ℕ → I}
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in Filter.atTop, c ≤ (p n : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    HoldsAAS (r := r) p (fun n H ↦
      (1 - ε) * (n : ℝ) /
        ((r : ℝ) - (p n : ℝ) - (r : ℝ) * (1 - (p n : ℝ)) ^ r +
          ((p n : ℝ) * (r : ℝ) + 1) * (1 - (p n : ℝ)) ^ r / (p n : ℝ) ^ 2) ≤
        (maxOrderedLoosePathLength H : ℝ) ∧
      (maxOrderedLoosePathLength H : ℝ) ≤
        (1 + ε) * (n : ℝ) *
          (1 / (r : ℝ) + 1 / ((r : ℝ) * ((r : ℝ) - 2 + (p n : ℝ)⁻¹)))) :=
  (sec3_lower_bound_const hr hc hε).and (maxOrderedLoosePathLength_aas_le_const hr hc hε)

/-- **Corollary 1.2** (`\label{cor:main1}`, `L221–226`): for constant `0 < p` and every `ε > 0`,
there exists `r₀ : ℕ` such that for all `r ≥ r₀`, a.a.s.
`(1/r - ε) * n ≤ ℓ_max ≤ (1/r + ε) * n`.
(Generalizes the paper's `0 < p < 1` hypothesis to all `0 < p ≤ 1`.) -/
theorem corollary_1_2 {p : I} (hp : 0 < (p : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
      HoldsAAS (r := r) (fun _ ↦ p) (fun n H ↦
        (1 / (r : ℝ) - ε) * (n : ℝ) ≤ (maxOrderedLoosePathLength H : ℝ) ∧
          (maxOrderedLoosePathLength H : ℝ) ≤ (1 / (r : ℝ) + ε) * (n : ℝ)) := by
  let q : ℝ := 1 - (p : ℝ)
  have hq0 : 0 ≤ q := sub_nonneg.mpr p.2.2
  have hq1 : q < 1 := sub_lt_self 1 hp
  have hq_abs : |q| < 1 := abs_lt.mpr ⟨by linarith, hq1⟩
  have hlim_err : Tendsto
      (fun r : ℕ ↦ ((p : ℝ) * (r : ℝ) + 1) * q ^ r / (p : ℝ) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℕ ↦ (r : ℝ) * q ^ r) atTop (𝓝 0) :=
      tendsto_self_mul_const_pow_of_abs_lt_one hq_abs
    have h2 : Tendsto (fun r : ℕ ↦ q ^ r) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
    have hnum : Tendsto (fun r : ℕ ↦ ((p : ℝ) * (r : ℝ) + 1) * q ^ r) atTop (𝓝 0) := by
      simpa [add_mul, mul_assoc] using (h1.const_mul (p : ℝ)).add h2
    simpa [zero_div] using hnum.div_const ((p : ℝ) ^ 2)
  have hlim_inv : Tendsto (fun r : ℕ ↦ 1 / ((r : ℝ) * ((r : ℝ) - 1))) atTop (𝓝 0) := by
    have hprod : Tendsto (fun r : ℕ ↦ (r : ℝ) * ((r : ℝ) - 1)) atTop atTop :=
      Filter.Tendsto.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop
        (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop)
    exact tendsto_const_nhds.div_atTop hprod
  have hlim_sq : Tendsto (fun r : ℕ ↦ (1 : ℝ) / (r : ℝ) ^ 2) atTop (𝓝 0) := by
    have hpow : Tendsto (fun r : ℕ ↦ ((r : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop
    simpa only [one_div] using hpow
  have hev : ∀ᶠ r : ℕ in atTop,
      2 ≤ r ∧
      ((p : ℝ) * (r : ℝ) + 1) * q ^ r / (p : ℝ) ^ 2 ≤ 1 ∧
      1 / ((r : ℝ) * ((r : ℝ) - 1)) ≤ ε ∧
      (1 : ℝ) / (r : ℝ) ^ 2 ≤ ε :=
    (eventually_ge_atTop 2).and
      ((hlim_err.eventually (gt_mem_nhds zero_lt_one)).mono (fun _ h ↦ h.le) |>.and
        (((hlim_inv.eventually (gt_mem_nhds hε)).mono (fun _ h ↦ h.le)).and
          ((hlim_sq.eventually (gt_mem_nhds hε)).mono (fun _ h ↦ h.le))))
  obtain ⟨r₀, hr₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨r₀, fun r hr_ge ↦ ?_⟩
  obtain ⟨hr2, herr1, hinv_le, hsq_le⟩ := hr₀ r hr_ge
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr2
    linarith
  have hlb_aas := sec3_lower_bound_const hr2
    ⟨(p : ℝ), hp, Eventually.of_forall fun _ ↦ le_rfl⟩ (half_pos hε)
  refine hlb_aas.mono fun n H hH ↦ ⟨?_, ?_⟩
  · by_cases hneg : 1 / (r : ℝ) - ε ≤ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg hneg (Nat.cast_nonneg n)).trans (Nat.cast_nonneg _)
    · push Not at hneg
      have h1_er : 0 < 1 - ε * (r : ℝ) := by
        have hmul := (lt_div_iff₀ hr_pos).mp (sub_pos.mp hneg)
        linarith
      let D : ℝ := (r : ℝ) - (p : ℝ) - (r : ℝ) * (1 - (p : ℝ)) ^ r +
        ((p : ℝ) * (r : ℝ) + 1) * (1 - (p : ℝ)) ^ r / (p : ℝ) ^ 2
      have hD_pos : 0 < D := by
        have hEx_pos : 0 < expectedGreedyStep r p := by
          obtain ⟨c₁, _, hc₁, _, hbd⟩ := exists_const_le_expectedGreedyStep_le hr2
          exact lt_of_lt_of_le (div_pos hc₁ (Real.rpow_pos_of_pos hp _)) (hbd p hp).1
        exact hEx_pos.trans_le (expectedGreedyStep_ge_and_le hr2 hp).2
      have hD_le : D ≤ (r : ℝ) + 1 := by
        have hq_nn : 0 ≤ (r : ℝ) * (1 - (p : ℝ)) ^ r :=
          mul_nonneg (Nat.cast_nonneg r) (pow_nonneg hq0 r)
        have herr1' : ((p : ℝ) * (r : ℝ) + 1) * (1 - (p : ℝ)) ^ r / (p : ℝ) ^ 2 ≤ 1 := herr1
        linarith [p.2.1]
      have her2 : 1 ≤ ε * (r : ℝ) ^ 2 := by
        have := (div_le_iff₀ (sq_pos_of_pos hr_pos)).mp hsq_le
        linarith
      have hfrac_le : 1 / (r : ℝ) - ε ≤ (1 - ε / 2) / D := by
        have h1 : 1 / (r : ℝ) - ε = (1 - ε * (r : ℝ)) / (r : ℝ) := by field_simp [hr_pos.ne']
        have h2 : (1 - ε * (r : ℝ)) / (r : ℝ) ≤ (1 - ε / 2) / ((r : ℝ) + 1) := by
          rw [div_le_div_iff₀ hr_pos (by positivity)]
          nlinarith [hr_pos]
        have h3 : (1 - ε / 2) / ((r : ℝ) + 1) ≤ (1 - ε / 2) / D :=
          div_le_div_of_nonneg_left (by nlinarith [hr_pos]) hD_pos hD_le
        exact h1 ▸ h2.trans h3
      calc (1 / (r : ℝ) - ε) * (n : ℝ)
          ≤ ((1 - ε / 2) / D) * (n : ℝ) := mul_le_mul_of_nonneg_right hfrac_le (Nat.cast_nonneg n)
        _ = (1 - ε / 2) * (n : ℝ) / D := by ring
        _ ≤ (maxOrderedLoosePathLength H : ℝ) := hH
  · have hdet : (maxOrderedLoosePathLength H : ℝ) ≤ (n : ℝ) / ((r : ℝ) - 1) := by
      simpa using maxOrderedLoosePathLength_le_div_real H hr2
    have hsplit : (n : ℝ) / ((r : ℝ) - 1) =
        (n : ℝ) * (1 / (r : ℝ) + 1 / ((r : ℝ) * ((r : ℝ) - 1))) := by
      field_simp [hr_pos.ne', hr1_pos.ne']; ring
    calc (maxOrderedLoosePathLength H : ℝ)
        ≤ (n : ℝ) / ((r : ℝ) - 1) := hdet
      _ = (n : ℝ) * (1 / (r : ℝ) + 1 / ((r : ℝ) * ((r : ℝ) - 1))) := hsplit
      _ ≤ (n : ℝ) * (1 / (r : ℝ) + ε) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)
      _ = (1 / (r : ℝ) + ε) * (n : ℝ) := mul_comm _ _

/-- **Corollary 1.3** (`\label{cor:main2}`, `L228–233`): for `2 ≤ r` and `p = 1 - o(1)` (i.e.,
`(p n : ℝ) → 1`), for every `ε > 0`, a.a.s.
`(1 - ε) * n / (r - 1) ≤ ℓ_max ≤ (1 + ε) * n / (r - 1)` (with the upper bound holding
deterministically as `ℓ_max ≤ n / (r - 1)`). -/
theorem corollary_1_3 {r : ℕ} (hr : 2 ≤ r) {p : ℕ → I}
    (hp : Tendsto (fun n ↦ (p n : ℝ)) atTop (𝓝 1)) {ε : ℝ} (hε : 0 < ε) :
    HoldsAAS (r := r) p (fun n H ↦
      (1 - ε) * (n : ℝ) / ((r : ℝ) - 1) ≤ (maxOrderedLoosePathLength H : ℝ) ∧
        (maxOrderedLoosePathLength H : ℝ) ≤ (1 + ε) * (n : ℝ) / ((r : ℝ) - 1)) := by
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hc : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in Filter.atTop, c ≤ (p n : ℝ) := by
    refine ⟨1 / 2, by norm_num, ?_⟩
    filter_upwards [hp.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn
    exact hn.le
  let D : ℕ → ℝ := fun n ↦ (r : ℝ) - (p n : ℝ) - (r : ℝ) * (1 - (p n : ℝ)) ^ r +
    ((p n : ℝ) * (r : ℝ) + 1) * (1 - (p n : ℝ)) ^ r / (p n : ℝ) ^ 2
  have hD_lim : Tendsto D atTop (𝓝 ((r : ℝ) - 1)) := by
    have h1mp : Tendsto (fun n ↦ 1 - (p n : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hp
    have hpow : Tendsto (fun n ↦ (1 - (p n : ℝ)) ^ r) atTop (𝓝 0) := by
      simpa [zero_pow (by omega : r ≠ 0)] using h1mp.pow r
    have hnum : Tendsto (fun n ↦ ((p n : ℝ) * (r : ℝ) + 1) * (1 - (p n : ℝ)) ^ r)
        atTop (𝓝 0) := by
      simpa using ((hp.mul_const (r : ℝ)).add tendsto_const_nhds).mul hpow
    have hden : Tendsto (fun n ↦ (p n : ℝ) ^ 2) atTop (𝓝 1) := by simpa using hp.pow 2
    have hdiv : Tendsto (fun n ↦ (((p n : ℝ) * (r : ℝ) + 1) * (1 - (p n : ℝ)) ^ r) /
        ((p n : ℝ) ^ 2)) atTop (𝓝 0) := by
      have h0 : ((fun n ↦ ((p n : ℝ) * (r : ℝ) + 1) * (1 - (p n : ℝ)) ^ r) /
          (fun n ↦ (p n : ℝ) ^ 2)) =
          fun n ↦ (((p n : ℝ) * (r : ℝ) + 1) * (1 - (p n : ℝ)) ^ r) / (p n : ℝ) ^ 2 := rfl
      simpa only [zero_div, h0] using hnum.div hden one_ne_zero
    have hsum := ((tendsto_const_nhds (x := (r : ℝ))).sub hp).sub (hpow.const_mul (r : ℝ)) |>.add
      hdiv
    simpa [D] using hsum
  have hlb_aas : HoldsAAS (r := r) p
      (fun n H ↦ (1 - ε) * (n : ℝ) / ((r : ℝ) - 1) ≤ (maxOrderedLoosePathLength H : ℝ)) := by
    by_cases hε1 : 1 ≤ ε
    · refine holdsAAS_of_compl_tendsto_zero ?_
      have h0 : (fun n : ℕ ↦ (hypergraphMeasure r (Fin n) (p n)).real
          {ω | ¬ (1 - ε) * (n : ℝ) / ((r : ℝ) - 1) ≤
            (maxOrderedLoosePathLength (fromEdgeConfig ω) : ℝ)}) = fun _ ↦ 0 := by
        ext n
        have hempty : {ω : EdgeConfig r (Fin n) |
            ¬ (1 - ε) * (n : ℝ) / ((r : ℝ) - 1) ≤
              (maxOrderedLoosePathLength (fromEdgeConfig ω) : ℝ)} = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ hω <|
            (div_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))
              hr1_pos.le).trans (Nat.cast_nonneg _)
        rw [hempty, measureReal_empty]
      rw [h0]; exact tendsto_const_nhds
    · have hε_lt : ε < 1 := lt_of_not_ge hε1
      have hquot_lim : Tendsto (fun n ↦ (1 - ε / 2) / D n) atTop
          (𝓝 ((1 - ε / 2) / ((r : ℝ) - 1))) :=
        tendsto_const_nhds.div hD_lim hr1_pos.ne'
      have hlt_lim : (1 - ε) / ((r : ℝ) - 1) < (1 - ε / 2) / ((r : ℝ) - 1) :=
        div_lt_div_of_pos_right (by linarith) hr1_pos
      refine (sec3_lower_bound_const hr hc (half_pos hε)).mono_eventually ?_
      filter_upwards [hquot_lim.eventually (lt_mem_nhds hlt_lim)] with n hqn H hH
      calc (1 - ε) * (n : ℝ) / ((r : ℝ) - 1)
          = ((1 - ε) / ((r : ℝ) - 1)) * (n : ℝ) := by ring
        _ ≤ ((1 - ε / 2) / D n) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hqn.le (Nat.cast_nonneg n)
        _ = (1 - ε / 2) * (n : ℝ) / D n := by ring
        _ ≤ (maxOrderedLoosePathLength H : ℝ) := hH
  refine hlb_aas.mono fun n H hlb ↦ ⟨hlb, ?_⟩
  have hdet : (maxOrderedLoosePathLength H : ℝ) ≤ (n : ℝ) / ((r : ℝ) - 1) := by
    simpa using maxOrderedLoosePathLength_le_div_real H hr
  calc (maxOrderedLoosePathLength H : ℝ)
      ≤ (n : ℝ) / ((r : ℝ) - 1) := hdet
    _ = 1 * (n : ℝ) / ((r : ℝ) - 1) := by ring
    _ ≤ (1 + ε) * (n : ℝ) / ((r : ℝ) - 1) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
          hr1_pos.le

/-- **Section 1 Remark** (`L235–237`): the deterministic upper bound `ℓ_max ≤ |V| / (r - 1) =
|V| * (1/r + 1/(r*(r-1)))` holds unconditionally, and for `0 < p < 1` the second term
`1 / (r * (r - 2 + p⁻¹))` in `theorem_1_1` is strictly smaller than `1 / (r * (r - 1))`. -/
theorem remark_trivial_upper_bound_strict {r : ℕ} (hr : 2 ≤ r)
    {V : Type*} [LinearOrder V] [Fintype V]
    (H : TauCeti.UniformHypergraph r V) {p : I} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    (maxOrderedLoosePathLength H : ℝ) ≤
        (Fintype.card V : ℝ) * (1 / (r : ℝ) + 1 / ((r : ℝ) * ((r : ℝ) - 1))) ∧
      1 / ((r : ℝ) * ((r : ℝ) - 2 + (p : ℝ)⁻¹)) < 1 / ((r : ℝ) * ((r : ℝ) - 1)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hsplit : (Fintype.card V : ℝ) / ((r : ℝ) - 1) =
      (Fintype.card V : ℝ) * (1 / (r : ℝ) + 1 / ((r : ℝ) * ((r : ℝ) - 1))) := by
    field_simp [hr_pos.ne', hr1_pos.ne']; ring
  have hinv_gt : 1 < (p : ℝ)⁻¹ := one_lt_inv₀ hp0 |>.mpr hp1
  refine ⟨(maxOrderedLoosePathLength_le_div_real H hr).trans_eq hsplit, ?_⟩
  exact div_lt_div_of_pos_left zero_lt_one (mul_pos hr_pos hr1_pos)
    (mul_lt_mul_of_pos_left (by linarith) hr_pos)

/-- **Theorem 1.4 (upper sparse range)** (`\label{thm:main2}`, `L238–243`):
for `2 ≤ r` and `√(log n) / n^((r-1)/4) ≪ p n`, a.a.s. `ℓ_max = Θ(n * (p n)^(1/(r-1)))`.
(Generalizes the paper's `p = o(1)` assumption.) -/
theorem theorem_1_4_upper_range {r : ℕ} (hr : 2 ≤ r) {p : ℕ → I}
    (hp : (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ (((r : ℝ) - 1) / 4))
      =o[Filter.atTop] (fun n ↦ (p n : ℝ))) :
    ∃ c₁ C₂ : ℝ, 0 < c₁ ∧ 0 < C₂ ∧
      HoldsAAS (r := r) p (fun n H ↦
        c₁ * (n : ℝ) * (p n : ℝ) ^ (1 / ((r : ℝ) - 1)) ≤ (maxOrderedLoosePathLength H : ℝ) ∧
          (maxOrderedLoosePathLength H : ℝ) ≤ C₂ * (n : ℝ) * (p n : ℝ) ^ (1 / ((r : ℝ) - 1))) := by
  have hlog_le_f0 : ∀ᶠ n : ℕ in atTop,
      (Real.log (n : ℝ)) ^ (r - 1) / (n : ℝ) ^ (r - 1) ≤
        Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ (((r : ℝ) - 1) / 4) := by
    have hlim : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (r - 1) /
        (n : ℝ) ^ (3 * ((r : ℝ) - 1) / 4)) atTop (𝓝 0) := by
      have h1 :=
        ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).tendsto_div_nhds_zero).comp
          tendsto_natCast_atTop_atTop
      have hpow := h1.pow (r - 1)
      rw [zero_pow (by omega : r - 1 ≠ 0)] at hpow
      refine hpow.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by positivity
      dsimp only [Function.comp_def]
      rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (3 / 4 : ℝ)), ← Real.rpow_mul hn_pos.le,
        Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
      congr 2; ring
    have hlog3 : 1 < Real.log (3 : ℝ) := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      exact Real.exp_one_lt_d9.trans (by norm_num)
    filter_upwards [eventually_ge_atTop 3,
      hlim.eventually (gt_mem_nhds zero_lt_one)] with n hn3 hle1
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_ge1 : 1 ≤ Real.log (n : ℝ) :=
      hlog3.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn3))
    have hsqrt_ge1 : 1 ≤ Real.sqrt (Real.log (n : ℝ)) := Real.one_le_sqrt.mpr hlog_ge1
    have hn_split : (n : ℝ) ^ (r - 1) =
        (n : ℝ) ^ (3 * ((r : ℝ) - 1) / 4) * (n : ℝ) ^ (((r : ℝ) - 1) / 4) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ r),
        Nat.cast_one]
      congr 1; ring
    calc (Real.log (n : ℝ)) ^ (r - 1) / (n : ℝ) ^ (r - 1)
        = ((Real.log (n : ℝ)) ^ (r - 1) / (n : ℝ) ^ (3 * ((r : ℝ) - 1) / 4)) *
            (1 / (n : ℝ) ^ (((r : ℝ) - 1) / 4)) := by
          rw [hn_split]; ring
      _ ≤ 1 * (Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ (((r : ℝ) - 1) / 4)) := by
          gcongr
      _ = Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ (((r : ℝ) - 1) / 4) := one_mul _
  have hp_O : (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (r - 1) / (n : ℝ) ^ (r - 1)) =O[atTop]
      (fun n ↦ (p n : ℝ)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop 2, hlog_le_f0, hp.bound one_pos] with n hn2 hlf hpn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (p n).2.1, one_mul] at hpn ⊢
    exact hlf.trans hpn
  obtain ⟨c₁, hc₁_pos, hlb⟩ := sec3_lower_bound_sparse hr hp
  obtain ⟨C₂, hC₂_pos, hub⟩ := maxOrderedLoosePathLength_aas_le_firstMoment hr hp_O
  exact ⟨c₁, C₂, hc₁_pos, hC₂_pos, hlb.and hub⟩

/-- **Theorem 1.4 (lower sparse range)** (`\label{thm:main2}`, `L238–243`):
for `2 ≤ r` and `Ω((log n)^(r-1) / n^(r-1)) = p ≪ 1 / n^((r-1)/2)`, a.a.s.
`ℓ_max = Θ(n * (p n)^(1/(r-1)))`. -/
theorem theorem_1_4_lower_range {r : ℕ} (hr : 2 ≤ r) {p : ℕ → I}
    (hp_low : (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (r - 1) / (n : ℝ) ^ (r - 1)) =O[Filter.atTop]
      (fun n ↦ (p n : ℝ)))
    (hp_high : IsMuchLess (fun n ↦ (p n : ℝ))
      (fun n ↦ 1 / (n : ℝ) ^ (((r : ℝ) - 1) / 2))) :
    ∃ c₁ C₂ : ℝ, 0 < c₁ ∧ 0 < C₂ ∧
      HoldsAAS (r := r) p (fun n H ↦
        c₁ * (n : ℝ) * (p n : ℝ) ^ (1 / ((r : ℝ) - 1)) ≤ (maxOrderedLoosePathLength H : ℝ) ∧
          (maxOrderedLoosePathLength H : ℝ) ≤ C₂ * (n : ℝ) * (p n : ℝ) ^ (1 / ((r : ℝ) - 1))) := by
  obtain ⟨c₁, hc₁, hlb⟩ := exists_const_holdsAAS_le_maxOrderedLoosePathLength_sec5 hr hp_low hp_high
  obtain ⟨C₂, hC₂, hub⟩ := maxOrderedLoosePathLength_aas_le_firstMoment hr hp_low
  exact ⟨c₁, C₂, hc₁, hC₂, hlb.and hub⟩

/-- **Theorem 1.4** (`\label{thm:main2}`, `L238–243`): for `2 ≤ r`, if either
`√(log n) / n^((r-1)/4) ≪ p` or `Ω((log n)^(r-1)/n^(r-1)) = p ≪ 1/n^((r-1)/2)`, then a.a.s.
`ℓ_max = Θ(n * p^(1/(r-1)))`. -/
theorem theorem_1_4 {r : ℕ} (hr : 2 ≤ r) {p : ℕ → I}
    (hp : (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ (((r : ℝ) - 1) / 4))
        =o[Filter.atTop] (fun n ↦ (p n : ℝ)) ∨
      ((fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (r - 1) / (n : ℝ) ^ (r - 1)) =O[Filter.atTop]
        (fun n ↦ (p n : ℝ)) ∧
      IsMuchLess (fun n ↦ (p n : ℝ)) (fun n ↦ 1 / (n : ℝ) ^ (((r : ℝ) - 1) / 2)))) :
    ∃ c₁ C₂ : ℝ, 0 < c₁ ∧ 0 < C₂ ∧
      HoldsAAS (r := r) p (fun n H ↦
        c₁ * (n : ℝ) * (p n : ℝ) ^ (1 / ((r : ℝ) - 1)) ≤ (maxOrderedLoosePathLength H : ℝ) ∧
          (maxOrderedLoosePathLength H : ℝ) ≤ C₂ * (n : ℝ) * (p n : ℝ) ^ (1 / ((r : ℝ) - 1))) := by
  rcases hp with h_hi | ⟨h_lo, h_mid⟩
  · exact theorem_1_4_upper_range hr h_hi
  · exact theorem_1_4_lower_range hr h_lo h_mid

/-- **Theorem 1.5** (`\label{thm:main3}`, `L247–252`): for `2 ≤ r` and
`Ω(1 / n^((r-1)/2)) = p`, a.a.s.
`c₁ * n * (p / log n)^(1/(r-1)) ≤ ℓ_max ≤ C₂ * n * p^(1/(r-1))`.
(Generalizes the paper's `p = O(√(log n)/n^((r-1)/4))` upper restriction.) -/
theorem theorem_1_5 {r : ℕ} (hr : 2 ≤ r) {p : ℕ → I}
    (hp_low : (fun n : ℕ ↦ 1 / (n : ℝ) ^ (((r : ℝ) - 1) / 2)) =O[Filter.atTop]
      (fun n ↦ (p n : ℝ))) :
    ∃ c₁ C₂ : ℝ, 0 < c₁ ∧ 0 < C₂ ∧
      HoldsAAS (r := r) p (fun n H ↦
        c₁ * (n : ℝ) * ((p n : ℝ) / Real.log (n : ℝ)) ^ (1 / ((r : ℝ) - 1)) ≤
          (maxOrderedLoosePathLength H : ℝ) ∧
        (maxOrderedLoosePathLength H : ℝ) ≤
          C₂ * (n : ℝ) * (p n : ℝ) ^ (1 / ((r : ℝ) - 1))) := by
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hlog_O_half : (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (r - 1) / (n : ℝ) ^ (r - 1)) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ (((r : ℝ) - 1) / 2)) := by
    have hlim : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (r - 1) /
        (n : ℝ) ^ (((r : ℝ) - 1) / 2)) atTop (𝓝 0) := by
      have h1 :=
        ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero).comp
          tendsto_natCast_atTop_atTop
      have hpow := h1.pow (r - 1)
      rw [zero_pow (by omega : r - 1 ≠ 0)] at hpow
      refine hpow.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by positivity
      dsimp only [Function.comp_def]
      rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 : ℝ)), ← Real.rpow_mul hn_pos.le,
        Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
      congr 2; ring
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop 2,
      hlim.eventually (gt_mem_nhds zero_lt_one)] with n hn2 hle1
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    have hn_split : (n : ℝ) ^ (r - 1) =
        (n : ℝ) ^ (((r : ℝ) - 1) / 2) * (n : ℝ) ^ (((r : ℝ) - 1) / 2) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ r),
        Nat.cast_one]
      congr 1; ring
    calc (Real.log (n : ℝ)) ^ (r - 1) / (n : ℝ) ^ (r - 1)
        = ((Real.log (n : ℝ)) ^ (r - 1) / (n : ℝ) ^ (((r : ℝ) - 1) / 2)) *
            (1 / (n : ℝ) ^ (((r : ℝ) - 1) / 2)) := by
          rw [hn_split]; ring
      _ ≤ 1 * (1 / (n : ℝ) ^ (((r : ℝ) - 1) / 2)) := by gcongr
      _ = 1 / (n : ℝ) ^ (((r : ℝ) - 1) / 2) := one_mul _
  obtain ⟨c₁, hc₁, hlb⟩ := sec4_lower_bound hr hp_low
  obtain ⟨C₂, hC₂, hub⟩ :=
    maxOrderedLoosePathLength_aas_le_firstMoment hr (hlog_O_half.trans hp_low)
  exact ⟨c₁, C₂, hc₁, hC₂, hlb.and hub⟩

/-- **Theorem 1.6** (`\label{thm:main4}`, `L255–265`): for `3 ≤ r`, `1 ≪ ω ≪ log n`, and
`1 / n^(r - 1 + 1/ω) ≤ p = O((log n)^(r-1) / n^(r-1))`, there exists `1 ≪ ℓ₀ = O(log n)` solving
`(n / ℓ₀)^(r - 1 + 1/ℓ₀) * p = 1` such that a.a.s. `ℓ_max = Θ(ℓ₀)`. -/
theorem theorem_1_6 {r : ℕ} (hr : 3 ≤ r) {ω : ℕ → ℝ}
    (hω_top : Filter.Tendsto ω Filter.atTop Filter.atTop)
    (hω_ll : IsMuchLess ω (fun n ↦ Real.log (n : ℝ))) {p : ℕ → I}
    (hp_low : ∀ᶠ n : ℕ in Filter.atTop,
      1 / (n : ℝ) ^ ((r : ℝ) - 1 + 1 / ω n) ≤ (p n : ℝ))
    (hp_high : (fun n : ℕ ↦ (p n : ℝ)) =O[Filter.atTop]
      (fun n ↦ (Real.log (n : ℝ)) ^ (r - 1) / (n : ℝ) ^ (r - 1))) :
    ∃ ℓ₀ : ℕ → ℝ,
      Filter.Tendsto ℓ₀ Filter.atTop Filter.atTop ∧
      ℓ₀ =O[Filter.atTop] (fun n ↦ Real.log (n : ℝ)) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        ((n : ℝ) / ℓ₀ n) ^ ((r : ℝ) - 1 + 1 / ℓ₀ n) * (p n : ℝ) = 1) ∧
      ∃ c₁ C₂ : ℝ, 0 < c₁ ∧ 0 < C₂ ∧
        HoldsAAS (r := r) p (fun n H ↦
          c₁ * ℓ₀ n ≤ (maxOrderedLoosePathLength H : ℝ) ∧
            (maxOrderedLoosePathLength H : ℝ) ≤ C₂ * ℓ₀ n) :=
  sec7_theorem_1_6 hr hω_top hω_ll hp_low hp_high

/-- **Theorem 1.7 (threshold part)** (`\label{thm:main5}`, `L267–268`): for `3 ≤ r`, `2 ≤ ℓ`, and
`1 / n^(r - 1 + 1/ℓ) ≪ p ≪ 1 / n^(r - 1 + 1/(ℓ+1))`, a.a.s. `ℓ_max = ℓ`. -/
theorem theorem_1_7_threshold {r ℓ : ℕ} (hr : 3 ≤ r) (hℓ : 2 ≤ ℓ) {p : ℕ → I}
    (hp_low : (fun n : ℕ ↦ 1 / (n : ℝ) ^ ((r : ℝ) - 1 + 1 / (ℓ : ℝ))) =o[Filter.atTop]
      (fun n ↦ (p n : ℝ)))
    (hp_high : IsMuchLess (fun n ↦ (p n : ℝ))
      (fun n ↦ 1 / (n : ℝ) ^ ((r : ℝ) - 1 + 1 / ((ℓ : ℝ) + 1)))) :
    HoldsAAS (r := r) p (fun _ H ↦ maxOrderedLoosePathLength H = ℓ) :=
  sec8_threshold_isLittleO hr hℓ hp_low hp_high

/-- **Theorem 1.7 (Poisson convergence part)** (`\label{thm:main5}`, `L270–271`): for `3 ≤ r`,
`2 ≤ ℓ`, `c > 0`, and `p n = c / n^(r - 1 + 1/ℓ)`, the count `orderedLoosePathCount ℓ` converges
in distribution to `Po(λ)` with `λ = c^ℓ / (ℓ * (r - 1) + 1)!`. -/
theorem theorem_1_7_poisson {r ℓ : ℕ} (hr : 3 ≤ r) (hℓ : 2 ≤ ℓ) {c : ℝ} (hc : 0 < c)
    {p : ℕ → I}
    (hp : ∀ᶠ n in Filter.atTop, (p n : ℝ) = c / (n : ℝ) ^ ((r : ℝ) - 1 + 1 / (ℓ : ℝ))) :
    MeasureTheory.TendstoInDistribution
      (fun n (ω : EdgeConfig r (Fin n)) ↦ orderedLoosePathCount ℓ (fromEdgeConfig ω))
      Filter.atTop id (fun n ↦ hypergraphMeasure r (Fin n) (p n))
      (ProbabilityTheory.poissonMeasure
        (NNReal.mk (c ^ ℓ / ((ℓ * (r - 1) + 1).factorial : ℝ)) (by positivity))) :=
  sec8_poisson_convergence hr hℓ hc hp

/-- **Theorem 1.7** (`\label{thm:main5}`, `L267–271`): sharp threshold `ℓ_max = ℓ` and Poisson
limit `Po(c^ℓ / (ℓ * (r - 1) + 1)!)`. -/
theorem theorem_1_7 {r ℓ : ℕ} (hr : 3 ≤ r) (hℓ : 2 ≤ ℓ) :
    (∀ {p : ℕ → I},
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ ((r : ℝ) - 1 + 1 / (ℓ : ℝ))) =o[Filter.atTop]
        (fun n ↦ (p n : ℝ)) →
      IsMuchLess (fun n ↦ (p n : ℝ))
        (fun n ↦ 1 / (n : ℝ) ^ ((r : ℝ) - 1 + 1 / ((ℓ : ℝ) + 1))) →
      HoldsAAS (r := r) p (fun _ H ↦ maxOrderedLoosePathLength H = ℓ)) ∧
    (∀ {c : ℝ} (hc : 0 < c) {p : ℕ → I},
      (∀ᶠ n in Filter.atTop, (p n : ℝ) = c / (n : ℝ) ^ ((r : ℝ) - 1 + 1 / (ℓ : ℝ))) →
      MeasureTheory.TendstoInDistribution
        (fun n (ω : EdgeConfig r (Fin n)) ↦ orderedLoosePathCount ℓ (fromEdgeConfig ω))
        Filter.atTop id (fun n ↦ hypergraphMeasure r (Fin n) (p n))
        (ProbabilityTheory.poissonMeasure
          (NNReal.mk (c ^ ℓ / ((ℓ * (r - 1) + 1).factorial : ℝ)) (by positivity)))) :=
  ⟨fun hp_low hp_high ↦ theorem_1_7_threshold hr hℓ hp_low hp_high,
   fun {_} hc {_} hp ↦ theorem_1_7_poisson hr hℓ hc hp⟩

/-- **Section 1 Remark** (`L273–278`): if `ω = Ω(log n)` (i.e., `c * log n ≤ ω n` eventually for
some `c > 0`), then `1 / n^(r - 1 + 1/ω) = Ω(1 / n^(r - 1))`. -/
theorem remark_sparse_threshold_exponent {r : ℕ} (hr : 1 ≤ r) {ω : ℕ → ℝ}
    (hω : ∃ c : ℝ, 0 < c ∧ ∀ᶠ (n : ℕ) in Filter.atTop, c * Real.log (n : ℝ) ≤ ω n) :
    (fun n : ℕ ↦ 1 / (n : ℝ) ^ (r - 1)) =O[Filter.atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ ((r : ℝ) - 1 + 1 / ω n)) := by
  rcases hω with ⟨c, hc_pos, hω_ge⟩
  refine Asymptotics.isBigO_iff.mpr ⟨Real.exp (1 / c), ?_⟩
  filter_upwards [eventually_ge_atTop 2, hω_ge] with n hn2 hωn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hω_pos : 0 < ω n := lt_of_lt_of_le (mul_pos hc_pos hlog_pos) hωn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hexp_le : 1 / ω n ≤ 1 / (c * Real.log (n : ℝ)) :=
    one_div_le_one_div_of_le (mul_pos hc_pos hlog_pos) hωn
  have hnpow_le : (n : ℝ) ^ (1 / ω n) ≤ Real.exp (1 / c) := by
    calc (n : ℝ) ^ (1 / ω n)
        ≤ (n : ℝ) ^ (1 / (c * Real.log (n : ℝ))) :=
          Real.rpow_le_rpow_of_exponent_le hn1 hexp_le
      _ = Real.exp (Real.log (n : ℝ) * (1 / (c * Real.log (n : ℝ)))) :=
          Real.rpow_def_of_pos hn_pos _
      _ = Real.exp (1 / c) := by congr 1; field_simp [hc_pos.ne', hlog_pos.ne']
  have hsplit : (n : ℝ) ^ ((r : ℝ) - 1 + 1 / ω n) =
      (n : ℝ) ^ (r - 1) * (n : ℝ) ^ (1 / ω n) := by
    rw [Real.rpow_add hn_pos, ← Real.rpow_natCast, Nat.cast_sub hr, Nat.cast_one]
  rw [hsplit]
  have hden_pos : 0 < (n : ℝ) ^ (r - 1) * (n : ℝ) ^ (1 / ω n) := by positivity
  rw [mul_one_div, div_le_div_iff₀ (by positivity) hden_pos]
  calc (1 : ℝ) * ((n : ℝ) ^ (r - 1) * (n : ℝ) ^ (1 / ω n))
      = (n : ℝ) ^ (r - 1) * (n : ℝ) ^ (1 / ω n) := one_mul _
    _ ≤ (n : ℝ) ^ (r - 1) * Real.exp (1 / c) :=
        mul_le_mul_of_nonneg_left hnpow_le (by positivity)
    _ = Real.exp (1 / c) * (n : ℝ) ^ (r - 1) := mul_comm _ _

/-- **Joint non-vacuity witness**: the main theorems (1.1, 1.4, 1.5, 1.6, and both parts of 1.7)
are jointly inhabited on concrete non-degenerate `unitInterval`-valued probability sequences. -/
theorem main_theorems_nonvacuous :
    (∃ (p : ℕ → I) (c₁ C₂ : ℝ), 0 < c₁ ∧ 0 < C₂ ∧
      HoldsAAS (r := 3) p (fun n H ↦
        c₁ * (n : ℝ) ≤ (maxOrderedLoosePathLength H : ℝ) ∧
          (maxOrderedLoosePathLength H : ℝ) ≤ C₂ * (n : ℝ))) ∧
    (∃ (p : ℕ → I) (c₁ C₂ : ℝ), 0 < c₁ ∧ 0 < C₂ ∧
      HoldsAAS (r := 3) p (fun n H ↦
        c₁ * (n : ℝ) * (p n : ℝ) ^ (1 / ((3 : ℝ) - 1)) ≤ (maxOrderedLoosePathLength H : ℝ) ∧
          (maxOrderedLoosePathLength H : ℝ) ≤ C₂ * (n : ℝ) * (p n : ℝ) ^ (1 / ((3 : ℝ) - 1)))) ∧
    (∃ (p : ℕ → I) (c₁ C₂ : ℝ), 0 < c₁ ∧ 0 < C₂ ∧
      HoldsAAS (r := 3) p (fun n H ↦
        c₁ * (n : ℝ) * ((p n : ℝ) / Real.log (n : ℝ)) ^ (1 / ((3 : ℝ) - 1)) ≤
          (maxOrderedLoosePathLength H : ℝ) ∧
        (maxOrderedLoosePathLength H : ℝ) ≤
          C₂ * (n : ℝ) * (p n : ℝ) ^ (1 / ((3 : ℝ) - 1)))) ∧
    (∃ (p : ℕ → I) (ℓ₀ : ℕ → ℝ),
      Filter.Tendsto ℓ₀ Filter.atTop Filter.atTop ∧
      ℓ₀ =O[Filter.atTop] (fun n ↦ Real.log (n : ℝ)) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        ((n : ℝ) / ℓ₀ n) ^ ((3 : ℝ) - 1 + 1 / ℓ₀ n) * (p n : ℝ) = 1) ∧
      ∃ c₁ C₂ : ℝ, 0 < c₁ ∧ 0 < C₂ ∧
        HoldsAAS (r := 3) p (fun n H ↦
          c₁ * ℓ₀ n ≤ (maxOrderedLoosePathLength H : ℝ) ∧
            (maxOrderedLoosePathLength H : ℝ) ≤ C₂ * ℓ₀ n)) ∧
    (∃ p : ℕ → I, HoldsAAS (r := 3) p (fun _ H ↦ maxOrderedLoosePathLength H = 2)) ∧
    (∃ p : ℕ → I, MeasureTheory.TendstoInDistribution
      (fun n (ω : EdgeConfig 3 (Fin n)) ↦ orderedLoosePathCount 2 (fromEdgeConfig ω))
      Filter.atTop id (fun n ↦ hypergraphMeasure 3 (Fin n) (p n))
      (ProbabilityTheory.poissonMeasure (NNReal.mk (1 / 120) (by norm_num)))) := by
  let p_half : I := ⟨1 / 2, by norm_num⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hc : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in Filter.atTop, c ≤ ((fun _ : ℕ ↦ p_half) n : ℝ) :=
      ⟨1 / 2, by norm_num, Eventually.of_forall fun _ ↦ le_rfl⟩
    have h11 := theorem_1_1 (by norm_num : 2 ≤ 3) hc (by norm_num : (0 : ℝ) < 1 / 2)
    refine ⟨fun _ ↦ p_half, 1 / 8, 3 / 2, by norm_num, by norm_num,
      h11.mono fun n H ⟨h1, h2⟩ ↦ ?_⟩
    have hp_val : (p_half : ℝ) = 1 / 2 := rfl
    refine ⟨?_, ?_⟩
    · have hden : ((3 : ℕ) : ℝ) - (p_half : ℝ) - ((3 : ℕ) : ℝ) * (1 - (p_half : ℝ)) ^ 3 +
          ((p_half : ℝ) * ((3 : ℕ) : ℝ) + 1) * (1 - (p_half : ℝ)) ^ 3 / (p_half : ℝ) ^ 2 =
          27 / 8 := by
        rw [hp_val]; norm_num
      have h1' : (1 - 1 / 2 : ℝ) * (n : ℝ) / (27 / 8) ≤ (maxOrderedLoosePathLength H : ℝ) := by
        simpa only [hden] using h1
      linarith
    · have hfac : (1 + (1 / 2 : ℝ)) * (n : ℝ) *
          (1 / ((3 : ℕ) : ℝ) + 1 / (((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) - 2 + (p_half : ℝ)⁻¹))) =
          (2 / 3 : ℝ) * (n : ℝ) := by
        rw [hp_val]; norm_num; ring
      have h2' : (maxOrderedLoosePathLength H : ℝ) ≤ (2 / 3 : ℝ) * (n : ℝ) := by
        simpa only [hfac] using h2
      linarith [Nat.cast_nonneg (α := ℝ) n]
  · let p_14 : ℕ → I := fun n ↦
      ⟨min 1 (1 / (n : ℝ) ^ (3 / 2 : ℝ)), le_min zero_le_one (by positivity), min_le_left _ _⟩
    have hp_ev : ∀ᶠ n in atTop, (p_14 n : ℝ) = 1 / (n : ℝ) ^ (3 / 2 : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact min_eq_right (div_le_one_of_le₀ (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))
        (by positivity))
    have hp_low : (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (3 - 1) / (n : ℝ) ^ (3 - 1)) =O[atTop]
        (fun n ↦ (p_14 n : ℝ)) := by
      have hlim : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 / 2 : ℝ))
          atTop (𝓝 0) := by
        have h1 := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
          ).comp tendsto_natCast_atTop_atTop
        have h2 : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ)) ^ 2)
            atTop (𝓝 0) := by
          simpa using h1.pow 2
        refine h2.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := by positivity
        rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)), ← Real.rpow_mul hn_pos.le]
        norm_num
      refine isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards [eventually_ge_atTop 1, hp_ev, hlim.eventually (gt_mem_nhds zero_lt_one)]
        with n hn1 hpn hle1
      have hn_pos : (0 : ℝ) < n := by positivity
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (p_14 n).2.1, one_mul, hpn]
      have hsplit : (n : ℝ) ^ (3 - 1) = (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_add hn_pos, ← Real.rpow_natCast]; norm_num
      calc (Real.log (n : ℝ)) ^ (3 - 1) / (n : ℝ) ^ (3 - 1)
          = ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 / 2 : ℝ)) * (1 / (n : ℝ) ^ (3 / 2 : ℝ)) := by
            rw [hsplit]; ring
        _ ≤ 1 * (1 / (n : ℝ) ^ (3 / 2 : ℝ)) := by gcongr
        _ = 1 / (n : ℝ) ^ (3 / 2 : ℝ) := one_mul _
    have hp_high : IsMuchLess (fun n ↦ (p_14 n : ℝ))
        (fun n ↦ 1 / (n : ℝ) ^ (((3 : ℝ) - 1) / 2)) := by
      have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
      refine (isMuchLess_iff _ _).mpr (hlim.congr' ?_)
      filter_upwards [eventually_ge_atTop 1, hp_ev] with n hn1 hpn
      have hn_pos : (0 : ℝ) < n := by positivity
      calc (n : ℝ) ^ (-(1 / 2 : ℝ))
          = (n : ℝ) ^ (((3 : ℝ) - 1) / 2 - (3 / 2 : ℝ)) := by norm_num
        _ = (n : ℝ) ^ (((3 : ℝ) - 1) / 2) / (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_sub hn_pos _ _
        _ = (p_14 n : ℝ) / (1 / (n : ℝ) ^ (((3 : ℝ) - 1) / 2)) := by
            rw [hpn, div_div_eq_mul_div, div_one, one_div_mul_eq_div]
    exact ⟨p_14, theorem_1_4 (by norm_num : 2 ≤ 3) (Or.inr ⟨hp_low, hp_high⟩)⟩
  · have hp_low : (fun n : ℕ ↦ 1 / (n : ℝ) ^ (((3 : ℝ) - 1) / 2)) =O[atTop]
        (fun _ ↦ (p_half : ℝ)) := by
      refine isBigO_iff.mpr ⟨2, ?_⟩
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg p_half.2.1,
        show ((3 : ℝ) - 1) / 2 = 1 by norm_num, Real.rpow_one]
      have hhalf : (p_half : ℝ) = 1 / 2 := rfl
      rw [hhalf]
      exact (div_le_one (by positivity : (0 : ℝ) < n)).mpr hn_ge1 |>.trans (by norm_num)
    exact ⟨fun _ ↦ p_half, theorem_1_5 (by norm_num : 2 ≤ 3) hp_low⟩
  · let ω : ℕ → ℝ := fun n ↦ Real.sqrt (Real.log (n : ℝ))
    let p_16 : ℕ → I := fun n ↦
      ⟨min 1 (1 / (n : ℝ) ^ (2 : ℕ)), le_min zero_le_one (by positivity), min_le_left _ _⟩
    have hp_ev : ∀ᶠ n in atTop, (p_16 n : ℝ) = 1 / (n : ℝ) ^ (2 : ℕ) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact min_eq_right (div_le_one_of_le₀ (one_le_pow₀ (by exact_mod_cast hn)) (by positivity))
    have hω_top : Tendsto ω atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hω_ll : IsMuchLess ω (fun n ↦ Real.log (n : ℝ)) := by
      have hlim : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      refine (isMuchLess_iff _ _).mpr (hlim.congr' ?_)
      filter_upwards [eventually_ge_atTop 2] with n hn2
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      calc (Real.log (n : ℝ)) ^ (-(1 / 2 : ℝ))
          = (Real.log (n : ℝ)) ^ ((1 / 2 : ℝ) - 1) := by norm_num
        _ = (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) / (Real.log (n : ℝ)) ^ (1 : ℝ) :=
            Real.rpow_sub hlog_pos _ _
        _ = (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) / Real.log (n : ℝ) := by rw [Real.rpow_one]
        _ = ω n / Real.log (n : ℝ) := by dsimp only [ω]; rw [Real.sqrt_eq_rpow]
    have hp_low : ∀ᶠ n : ℕ in atTop, 1 / (n : ℝ) ^ ((3 : ℝ) - 1 + 1 / ω n) ≤ (p_16 n : ℝ) := by
      filter_upwards [eventually_ge_atTop 3, hp_ev] with n hn3 hpn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hω_pos : 0 < ω n := Real.sqrt_pos.mpr hlog_pos
      rw [hpn]
      have hpow_le : (n : ℝ) ^ (2 : ℕ) ≤ (n : ℝ) ^ ((3 : ℝ) - 1 + 1 / ω n) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [div_pos one_pos hω_pos])
      exact one_div_le_one_div_of_le (by positivity) hpow_le
    have hp_high : (fun n ↦ (p_16 n : ℝ)) =O[atTop]
        (fun n ↦ (Real.log (n : ℝ)) ^ (3 - 1) / (n : ℝ) ^ (3 - 1)) := by
      refine isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards [eventually_ge_atTop 3, hp_ev] with n hn3 hpn
      have hn_pos : (0 : ℝ) < n := by positivity
      have h27 : (2.7182818286 : ℝ) ≤ 3 := by norm_num
      have hlog3 : 1 ≤ Real.log (n : ℝ) := by
        rw [Real.le_log_iff_exp_le hn_pos]
        exact Real.exp_one_lt_d9.le.trans (h27.trans (by exact_mod_cast hn3))
      rw [Real.norm_of_nonneg (p_16 n).2.1, Real.norm_of_nonneg (by positivity), one_mul, hpn]
      exact div_le_div_of_nonneg_right (one_le_pow₀ hlog3) (by positivity)
    exact ⟨p_16, theorem_1_6 (by norm_num : 3 ≤ 3) hω_top hω_ll hp_low hp_high⟩
  · let p_thr2 : ℕ → I := fun n ↦
      ⟨min 1 (1 / (n : ℝ) ^ (29 / 12 : ℝ)), le_min zero_le_one (by positivity), min_le_left _ _⟩
    have hp_ev : ∀ᶠ n in atTop, (p_thr2 n : ℝ) = 1 / (n : ℝ) ^ (29 / 12 : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact min_eq_right (div_le_one_of_le₀ (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))
        (by positivity))
    have hp_low : (fun n : ℕ ↦ 1 / (n : ℝ) ^ ((3 : ℝ) - 1 + 1 / (2 : ℝ))) =o[atTop]
        (fun n ↦ (p_thr2 n : ℝ)) := by
      refine isLittleO_iff_tendsto' ?_ |>.mpr ?_
      · filter_upwards [eventually_ge_atTop 1, hp_ev] with n hn hpn h0
        have hn_pos : (0 : ℝ) < n := by positivity
        rw [hpn] at h0; exact absurd h0 (by positivity)
      · have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 12 : ℝ))) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 12)).comp tendsto_natCast_atTop_atTop
        refine hlim.congr' ?_
        filter_upwards [eventually_ge_atTop 1, hp_ev] with n hn hpn
        have hn_pos : (0 : ℝ) < n := by positivity
        calc (n : ℝ) ^ (-(1 / 12 : ℝ))
            = (n : ℝ) ^ ((29 / 12 : ℝ) - ((3 : ℝ) - 1 + 1 / (2 : ℝ))) := by norm_num
          _ = (n : ℝ) ^ (29 / 12 : ℝ) / (n : ℝ) ^ ((3 : ℝ) - 1 + 1 / (2 : ℝ)) :=
              Real.rpow_sub hn_pos _ _
          _ = (1 / (n : ℝ) ^ ((3 : ℝ) - 1 + 1 / (2 : ℝ))) / (p_thr2 n : ℝ) := by
              rw [hpn, div_div_eq_mul_div, div_one, one_div_mul_eq_div]
    have hp_high : IsMuchLess (fun n ↦ (p_thr2 n : ℝ))
        (fun n ↦ 1 / (n : ℝ) ^ ((3 : ℝ) - 1 + 1 / ((2 : ℝ) + 1))) := by
      have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 12 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 12)).comp tendsto_natCast_atTop_atTop
      refine (isMuchLess_iff _ _).mpr (hlim.congr' ?_)
      filter_upwards [eventually_ge_atTop 1, hp_ev] with n hn hpn
      have hn_pos : (0 : ℝ) < n := by positivity
      calc (n : ℝ) ^ (-(1 / 12 : ℝ))
          = (n : ℝ) ^ (((3 : ℝ) - 1 + 1 / ((2 : ℝ) + 1)) - (29 / 12 : ℝ)) := by norm_num
        _ = (n : ℝ) ^ ((3 : ℝ) - 1 + 1 / ((2 : ℝ) + 1)) / (n : ℝ) ^ (29 / 12 : ℝ) :=
            Real.rpow_sub hn_pos _ _
        _ = (p_thr2 n : ℝ) / (1 / (n : ℝ) ^ ((3 : ℝ) - 1 + 1 / ((2 : ℝ) + 1))) := by
            rw [hpn, div_div_eq_mul_div, div_one, one_div_mul_eq_div]
    exact ⟨p_thr2, theorem_1_7_threshold (by norm_num : 3 ≤ 3) (by norm_num : 2 ≤ 2)
      hp_low hp_high⟩
  · let p_thr : ℕ → I := fun n ↦
      ⟨min 1 (1 / (n : ℝ) ^ ((3 : ℝ) - 1 + 1 / (2 : ℝ))),
        le_min zero_le_one (by positivity), min_le_left _ _⟩
    have hp_ev : ∀ᶠ n in Filter.atTop,
        (p_thr n : ℝ) = 1 / (n : ℝ) ^ ((3 : ℝ) - 1 + 1 / (2 : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) - 1 + 1 / (2 : ℝ)) :=
        Real.one_le_rpow hn1 (by norm_num)
      exact min_eq_right (div_le_one_of_le₀ hpow1 (by positivity))
    refine ⟨p_thr, ?_⟩
    simpa [Nat.factorial] using
      theorem_1_7_poisson (by norm_num : 3 ≤ 3) (by norm_num : 2 ≤ 2) zero_lt_one hp_ev

end Section1Theorems

end Papers.arxiv_2504_12196
