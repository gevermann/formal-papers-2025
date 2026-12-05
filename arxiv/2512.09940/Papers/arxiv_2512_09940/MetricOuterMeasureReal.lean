module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Johnston, "Totalities of Infinite
   Sets", arXiv:2512.09940 (v2), https://arxiv.org/abs/2512.09940. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Instances.CantorSet
public import Papers.arxiv_2512_09940.MetricOuterMeasureTotality

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Metric Outer Measures and Strategic Totality Pairs on ℝ and Normed Spaces

This module formalizes the `(ℝ, dist)`, iterated power-space `IterPower n ℝ`, and nontrivial real
normed space instantiations of Section 3 of William Johnston, *Totalities of Infinite Sets*
(`arXiv:2512.09940v2`), including nullity of the ternary Cantor set `cantorSet`, Theorem 1 on
`(ℝ, dist)` and `IterPower n ℝ`, strict separation `Ω_{-1} < Ω_0` between countably infinite sets
and `cantorSet`, the Section 3 Example `|(-1, 1)| = Ω_2 = |ℙ((-1, 1))| = |B_1({0})|`,
Continuum-Hypothesis cardinality preservation for `metricTotality` on `ℝ`, and strategic totality
pairs for arbitrary nontrivial real normed spaces `E` and their iterated power spaces
`IterPower n E`.

## Main declarations

- `Papers.arxiv_2512_09940.metricOuterMeasure_cantorSet`: `metricOuterMeasure ℝ cantorSet = 0`.
- `Papers.arxiv_2512_09940.strategicTotalityPair_iterPower_real` and
  `Papers.arxiv_2512_09940.strategicTotalityPair_real`: Section 3 Commentary iterated
  power-space theorem on `IterPower n ℝ` and Theorem 1 on `(ℝ, dist)`.
- `Papers.arxiv_2512_09940.metricTotality_natCast_lt_cantorSet` and
  `Papers.arxiv_2512_09940.hausdorffTotality_image_singleton_natCast_lt_cantorSet`: strict
  separation `Ω_{-1} < Ω_0` between countably infinite sets and `cantorSet` on `ℝ` and `Set ℝ`.
- `Papers.arxiv_2512_09940.section3Example_totality_eq`: Section 3 Example showing
  `metricTotality (Set.Ioo (-1 : ℝ) 1) = .omega 2 = hausdorffTotality {T : Set ℝ | T ⊆ A}` and
  `hausdorffTotality (hausdorffBall {(0 : ℝ)} 1) = .omega 2`.
- `Papers.arxiv_2512_09940.metricTotality_real_eq_imp_equiv`,
  `Papers.arxiv_2512_09940.not_metricTotality_real_imp_equiv_of_not_ch`, and
  `Papers.arxiv_2512_09940.metricTotality_real_eq_iff_equiv_iff_ch`: Continuum-Hypothesis
  characterization of cardinality preservation for `metricTotality` on `ℝ`.
- `Papers.arxiv_2512_09940.strategicTotalityPair_iterPower_normedSpace` and
  `Papers.arxiv_2512_09940.strategicTotalityPair_normedSpace`: Theorem 1 and iterated
  power-space strategic totality pairs for any nontrivial real normed space `E` (including Hilbert
  and Banach spaces such as `L²(ℝ)`).

## Source correspondence

- `TotalitiesOfInfiniteSetsArXiv.tex`, Section 3: separation `Ω_{-1} < Ω_0` (line 227), Theorem 1
  on `(ℝ, dist)` (lines 230–246), Example on `(-1, 1)` (line 248), CH cardinality preservation
  (line 251), and Commentary on iterated power spaces `IterPower n ℝ` and Hilbert/Banach spaces
  (line 253).

## Formalization notes

- Uses Mathlib's standard extended Hausdorff distance `Metric.hausdorffEDist` (`d_H(∅, T) = ⊤` for
  `T ≠ ∅`, `d_H(∅, ∅) = 0`), under which `hausdorffBall {(0 : ℝ)} 1 ⊆ {T : Set ℝ | T ⊆ (-1, 1)}`
  strictly while still attaining the same Hausdorff outer measure `2` and totality `Ω_2`; see
  `Papers/arxiv_2512_09940/README.md`.
-/

public section

namespace Papers.arxiv_2512_09940

open Set MeasureTheory Metric
open scoped ENNReal Topology

/-! ### Ternary Cantor Set Measure and Real Range Surjectivity -/

private theorem not_countable_cantorSet : ¬ cantorSet.Countable := by
  intro hc
  have : Countable cantorSet := hc.to_subtype
  have : Countable (ℕ → Bool) :=
    Function.Injective.countable cantorSetEquivNatToBool.symm.injective
  have hle : Cardinal.mk (ℕ → Bool) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  have hgt : Cardinal.aleph0 < Cardinal.mk (ℕ → Bool) := by
    rw [Cardinal.mk_pi]
    simp only [Cardinal.prod_const, Cardinal.mk_fintype, Fintype.card_bool, Nat.cast_ofNat,
      Cardinal.mk_denumerable, Cardinal.lift_id]
    exact Cardinal.cantor Cardinal.aleph0
  exact not_lt_of_ge hle hgt

private theorem cantorSet_subset_iUnion_ball (n : ℕ) :
    ∃ c : Fin (2 ^ n) → ℝ, cantorSet ⊆ ⋃ i, Metric.ball (c i) ((1 / 3 : ℝ) ^ n) := by
  induction n with
  | zero =>
    refine ⟨fun _ ↦ 1 / 2, fun x hx ↦ ?_⟩
    have hx01 := cantorSet_subset_unitInterval hx
    simp only [pow_zero, Set.mem_iUnion, Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨0, by linarith [hx01.1], by linarith [hx01.2]⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    let c' : Fin (2 ^ (n + 1)) → ℝ := fun k ↦
      if hk : (k : ℕ) < 2 ^ n then c ⟨k, hk⟩ / 3
      else (2 + c ⟨(k : ℕ) - 2 ^ n, by
        have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ, mul_two]
        have := k.isLt; omega⟩) / 3
    refine ⟨c', fun x hx ↦ ?_⟩
    rw [cantorSet_eq_union_halves] at hx
    simp only [Set.mem_iUnion, Metric.mem_ball, Real.dist_eq]
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hc hy)
      rw [Metric.mem_ball, Real.dist_eq] at hi
      refine ⟨⟨i, by have := i.isLt; rw [pow_succ, mul_two]; omega⟩, ?_⟩
      have hc' : c' ⟨i, by have := i.isLt; rw [pow_succ, mul_two]; omega⟩ = c i / 3 := by
        dsimp only [c']
        split_ifs with hk
        · rfl
        · exact absurd i.isLt hk
      rw [hc', ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), pow_succ,
        div_eq_mul_one_div]
      exact mul_lt_mul_of_pos_right hi (by norm_num)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hc hy)
      rw [Metric.mem_ball, Real.dist_eq] at hi
      refine ⟨⟨2 ^ n + i, by have := i.isLt; rw [pow_succ, mul_two]; omega⟩, ?_⟩
      have hc' : c' ⟨2 ^ n + i, by have := i.isLt; rw [pow_succ, mul_two]; omega⟩ =
          (2 + c i) / 3 := by
        dsimp only [c']
        split_ifs with hk
        · omega
        · have hidx :
              (⟨((⟨2 ^ n + i, by have := i.isLt; rw [pow_succ, mul_two]; omega⟩ :
                Fin (2 ^ (n + 1))) : ℕ) - 2 ^ n, by have := i.isLt; omega⟩ :
                Fin (2 ^ n)) = i := by
            ext
            simp only [Nat.add_sub_cancel_left]
          rw [hidx]
      rw [hc']
      have hsub : (2 + y) / 3 - (2 + c i) / 3 = (y - c i) / 3 := by ring
      rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), pow_succ, div_eq_mul_one_div]
      exact mul_lt_mul_of_pos_right hi (by norm_num)

/-- The ternary Cantor set has `metricOuterMeasure ℝ cantorSet = 0`. -/
theorem metricOuterMeasure_cantorSet : metricOuterMeasure ℝ cantorSet = 0 := by
  refine le_antisymm ?_ zero_le
  have hle : ∀ n : ℕ, metricOuterMeasure ℝ cantorSet ≤ ENNReal.ofReal (2 * (2 / 3 : ℝ) ^ n) := by
    intro n
    obtain ⟨c, hcov⟩ := cantorSet_subset_iUnion_ball n
    calc
      metricOuterMeasure ℝ cantorSet
        ≤ metricOuterMeasure ℝ (⋃ i : Fin (2 ^ n), Metric.ball (c i) ((1 / 3 : ℝ) ^ n)) :=
          (metricOuterMeasure ℝ).mono hcov
      _ ≤ ∑ i : Fin (2 ^ n), metricOuterMeasure ℝ (Metric.ball (c i) ((1 / 3 : ℝ) ^ n)) :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ _i : Fin (2 ^ n), ENNReal.ofReal (2 * (1 / 3 : ℝ) ^ n) :=
          Finset.sum_le_sum fun _ _ ↦ metricOuterMeasure_ball_le _ (by positivity)
      _ = (2 ^ n : ℝ≥0∞) * ENNReal.ofReal (2 * (1 / 3 : ℝ) ^ n) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal (2 * (2 / 3 : ℝ) ^ n) := by
          have hpow : (2 ^ n : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ n) := by simp
          rw [hpow, ← ENNReal.ofReal_mul (by positivity), mul_left_comm, ← mul_pow,
            show (2 : ℝ) * (1 / 3) = 2 / 3 by norm_num]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hεR : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  have htend : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) * (2 / 3 : ℝ) ^ n) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (2 / 3 : ℝ) < 1)).const_mul (2 : ℝ)
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hεR)).exists
  calc
    metricOuterMeasure ℝ cantorSet ≤ ENNReal.ofReal (2 * (2 / 3 : ℝ) ^ n) := hle n
    _ ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal hn.le
    _ = 0 + (ε : ℝ≥0∞) := by simp

private theorem metricOuterMeasure_real_surjective :
    ∀ s : ℝ≥0∞, ∃ A : Set ℝ, ¬ A.Countable ∧ metricOuterMeasure ℝ A = s := by
  intro s
  cases s with
  | top =>
    exact ⟨Set.univ, fun hc ↦ not_countable_cantorSet (hc.mono (Set.subset_univ _)),
      metricOuterMeasure_real_univ⟩
  | coe r =>
    rcases eq_or_ne r 0 with rfl | hr0
    · exact ⟨cantorSet, not_countable_cantorSet, metricOuterMeasure_cantorSet⟩
    · have hrpos : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr0)
      refine ⟨Set.Icc (0 : ℝ) (r : ℝ), ?_, ?_⟩
      · intro hc
        have hvol0 : MeasureTheory.volume (Set.Ioo (0 : ℝ) (r : ℝ)) = 0 :=
          (hc.mono Set.Ioo_subset_Icc_self).measure_zero MeasureTheory.volume
        rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at hvol0
        exact hrpos.not_ge hvol0
      · rw [metricOuterMeasure_real_Icc hrpos.le, sub_zero, ENNReal.ofReal_coe_nnreal]

/-! ### Theorem 1 and Iterated Power Spaces on `(ℝ, dist)` -/

/-- **Section 3 Commentary iterated power-space theorem** instantiated on `(ℝ, dist)` (line 253):
for every `n : ℕ`, `IterPower n ℝ` and `Set (IterPower n ℝ)` form a strategic totality pair with
`metricTotality Set.univ = .omega ⊤ = hausdorffTotality Set.univ`. -/
theorem strategicTotalityPair_iterPower_real (n : ℕ) :
    IsStrategicTotalityPair (metricTotality (X := IterPower n ℝ))
        (hausdorffTotality (X := IterPower n ℝ)) ∧
      metricTotality (Set.univ : Set (IterPower n ℝ)) = .omega ⊤ ∧
      hausdorffTotality (Set.univ : Set (Set (IterPower n ℝ))) = .omega ⊤ :=
  strategicTotalityPair_iterPower_of_surjective_base ℝ metricOuterMeasure_real_surjective n

/-- **Theorem 1** (and Section 3 Commentary full-space equality) instantiated on `(ℝ, dist)`:
the metric outer measure `m` and Hausdorff metric outer measure `μ` form a strategic totality
pair on `(Set ℝ, Set (Set ℝ))`, with `|ℝ| = Ω_∞ = |ℙ(ℝ)|`. -/
theorem strategicTotalityPair_real :
    IsStrategicTotalityPair (metricTotality (X := ℝ)) (hausdorffTotality (X := ℝ)) ∧
      metricTotality (Set.univ : Set ℝ) = .omega ⊤ ∧
      hausdorffTotality (Set.univ : Set (Set ℝ)) = .omega ⊤ :=
  strategicTotalityPair_iterPower_real 0

/-! ### Separation of `Ω_{-1}` and `Ω_0` on `ℝ` and `Set ℝ` -/

/-- On `ℝ`, countably infinite sets attain totality `Ω_{-1}` whereas the uncountable null set
`cantorSet` attains `Ω_0`, giving the strict separation `|ℕ| = Ω_{-1} < Ω_0 = |C|` (Section 3,
line 227). -/
theorem metricTotality_natCast_lt_cantorSet :
    metricTotality (Set.range ((↑) : ℕ → ℝ)) = .omega (-1) ∧
      metricTotality cantorSet = .omega 0 ∧
      metricTotality (Set.range ((↑) : ℕ → ℝ)) < metricTotality cantorSet := by
  have h1 : metricTotality (Set.range ((↑) : ℕ → ℝ)) = .omega (-1) :=
    metricTotality_of_countable_infinite (Set.infinite_range_of_injective Nat.cast_injective)
      (Set.countable_range _)
  have h2 : metricTotality cantorSet = .omega 0 := by
    rw [metricTotality_of_uncountable not_countable_cantorSet, metricOuterMeasure_cantorSet,
      EReal.coe_ennreal_zero]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2, TotalityVal.omega_lt_omega_iff]
  norm_num

/-- On `Set ℝ`, singleton images preserve the strict separation `Ω_{-1} < Ω_0` between
countably infinite collections and uncountable null collections. -/
theorem hausdorffTotality_image_singleton_natCast_lt_cantorSet :
    hausdorffTotality (Set.singleton '' Set.range ((↑) : ℕ → ℝ)) = .omega (-1) ∧
      hausdorffTotality (Set.singleton '' cantorSet) = .omega 0 ∧
      hausdorffTotality (Set.singleton '' Set.range ((↑) : ℕ → ℝ)) <
        hausdorffTotality (Set.singleton '' cantorSet) := by
  have h1 : hausdorffTotality (Set.singleton '' Set.range ((↑) : ℕ → ℝ)) = .omega (-1) :=
    hausdorffTotality_of_countable_infinite
      ((Set.infinite_range_of_injective Nat.cast_injective).image Set.singleton_injective.injOn)
      ((Set.countable_range _).image Set.singleton)
  have h2 : hausdorffTotality (Set.singleton '' cantorSet) = .omega 0 := by
    rw [hausdorffTotality_of_uncountable (not_countable_image_singleton not_countable_cantorSet),
      hausdorffOuterMeasure_image_singleton, metricOuterMeasure_cantorSet, EReal.coe_ennreal_zero]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2, TotalityVal.omega_lt_omega_iff]
  norm_num

/-! ### Section 3 Example (line 248) -/

/-- **Section 3 Example** (line 248): for `A = (-1, 1)` and `P = {T : Set ℝ | T ⊆ A}` (`ℙ(A)`),
both `A` and `P` (as well as the open Hausdorff ball `B₁({0}) ⊆ P`) have outer measure `2` and
totality `Ω₂`: `|(-1, 1)| = Ω_2 = |ℙ((-1, 1))| = |B_1({0})|`. -/
theorem section3Example_totality_eq :
    let A : Set ℝ := Set.Ioo (-1 : ℝ) 1
    let P : Set (Set ℝ) := {T : Set ℝ | T ⊆ A}
    metricOuterMeasure ℝ A = 2 ∧
      hausdorffOuterMeasure ℝ P = 2 ∧
      metricTotality A = .omega 2 ∧
      hausdorffTotality P = .omega 2 ∧
      metricTotality A = hausdorffTotality P ∧
      hausdorffBall {(0 : ℝ)} 1 ⊆ P ∧
      hausdorffOuterMeasure ℝ (hausdorffBall {(0 : ℝ)} 1) = 2 ∧
      hausdorffTotality (hausdorffBall {(0 : ℝ)} 1) = .omega 2 := by
  intro A P
  have hmA : metricOuterMeasure ℝ A = 2 := by
    refine le_antisymm ?_ ?_
    · have hball : A = Metric.ball (0 : ℝ) 1 := by
        ext x
        simp only [A, Set.mem_Ioo, Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      calc
        metricOuterMeasure ℝ A = metricOuterMeasure ℝ (Metric.ball (0 : ℝ) 1) := by rw [hball]
        _ ≤ ENNReal.ofReal (2 * 1) := metricOuterMeasure_ball_le (0 : ℝ) zero_lt_one
        _ = 2 := by norm_num
    · calc
        (2 : ℝ≥0∞) = MeasureTheory.volume A := by
          rw [Real.volume_Ioo]
          norm_num
        _ ≤ metricOuterMeasure ℝ A := volume_le_metricOuterMeasure A
  have himg_sub_ball : Set.singleton '' A ⊆ hausdorffBall {(0 : ℝ)} 1 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_hausdorffBall_iff]
    change Metric.hausdorffEDist {(0 : ℝ)} {x} < ENNReal.ofReal 1
    rw [Metric.hausdorffEDist_singleton, edist_dist, Real.dist_eq, zero_sub, abs_neg]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (abs_lt.mpr hx)
  have hball_sub : hausdorffBall {(0 : ℝ)} 1 ⊆ P := by
    intro T hT t ht
    rw [mem_hausdorffBall_iff] at hT
    have hed : edist t (0 : ℝ) < ENNReal.ofReal 1 := by
      calc
        edist t (0 : ℝ) = Metric.infEDist t {(0 : ℝ)} := Metric.infEDist_singleton.symm
        _ ≤ Metric.hausdorffEDist T {(0 : ℝ)} := Metric.infEDist_le_hausdorffEDist_of_mem ht
        _ = Metric.hausdorffEDist {(0 : ℝ)} T := Metric.hausdorffEDist_comm
        _ < ENNReal.ofReal 1 := hT
    rw [edist_dist, Real.dist_eq, sub_zero] at hed
    exact abs_lt.mp ((ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp hed)
  have himg_sub_P : Set.singleton '' A ⊆ P := himg_sub_ball.trans hball_sub
  have hμ_ball_ge : (2 : ℝ≥0∞) ≤ hausdorffOuterMeasure ℝ (hausdorffBall {(0 : ℝ)} 1) := by
    calc
      (2 : ℝ≥0∞) = metricOuterMeasure ℝ A := hmA.symm
      _ = hausdorffOuterMeasure ℝ (Set.singleton '' A) :=
        (hausdorffOuterMeasure_image_singleton A).symm
      _ ≤ hausdorffOuterMeasure ℝ (hausdorffBall {(0 : ℝ)} 1) :=
        (hausdorffOuterMeasure ℝ).mono himg_sub_ball
  have hμ_ball_le : hausdorffOuterMeasure ℝ (hausdorffBall {(0 : ℝ)} 1) ≤ 2 := by
    calc
      hausdorffOuterMeasure ℝ (hausdorffBall {(0 : ℝ)} 1) ≤ ENNReal.ofReal (2 * 1) :=
        hausdorffOuterMeasure_ball_le {(0 : ℝ)} zero_lt_one
      _ = 2 := by norm_num
  have hμ_ball : hausdorffOuterMeasure ℝ (hausdorffBall {(0 : ℝ)} 1) = 2 :=
    le_antisymm hμ_ball_le hμ_ball_ge
  have hμP_ge : (2 : ℝ≥0∞) ≤ hausdorffOuterMeasure ℝ P :=
    hμ_ball_ge.trans ((hausdorffOuterMeasure ℝ).mono hball_sub)
  have hμP_le : hausdorffOuterMeasure ℝ P ≤ 2 := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hεR : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
    let δ : ℝ := (ε : ℝ) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith [hεR]
    have hcov : P ⊆ {(∅ : Set ℝ)} ∪ hausdorffBall {(0 : ℝ)} (1 + δ) := by
      intro T hT
      rcases T.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
      · exact Or.inl rfl
      · refine Or.inr ?_
        rw [mem_hausdorffBall_iff]
        have hle1 : Metric.hausdorffEDist {(0 : ℝ)} T ≤ ENNReal.ofReal 1 := by
          refine Metric.hausdorffEDist_le_of_mem_edist ?_ ?_
          · rintro x hx
            rw [Set.mem_singleton_iff] at hx
            subst hx
            refine ⟨t₀, ht₀, ?_⟩
            rw [edist_dist, Real.dist_eq, zero_sub, abs_neg]
            exact ENNReal.ofReal_le_ofReal (abs_lt.mpr (hT ht₀)).le
          · intro t ht
            refine ⟨0, Set.mem_singleton (0 : ℝ), ?_⟩
            rw [edist_dist, Real.dist_eq, sub_zero]
            exact ENNReal.ofReal_le_ofReal (abs_lt.mpr (hT ht)).le
        exact hle1.trans_lt
          ((ENNReal.ofReal_lt_ofReal_iff (by linarith [hδ])).mpr (by linarith [hδ]))
    calc
      hausdorffOuterMeasure ℝ P
        ≤ hausdorffOuterMeasure ℝ ({(∅ : Set ℝ)} ∪ hausdorffBall {(0 : ℝ)} (1 + δ)) :=
          (hausdorffOuterMeasure ℝ).mono hcov
      _ ≤ hausdorffOuterMeasure ℝ {(∅ : Set ℝ)} +
            hausdorffOuterMeasure ℝ (hausdorffBall {(0 : ℝ)} (1 + δ)) :=
          measure_union_le _ _
      _ ≤ 0 + ENNReal.ofReal (2 * (1 + δ)) := by
          rw [hausdorffOuterMeasure_singleton]
          exact add_le_add le_rfl (hausdorffOuterMeasure_ball_le {(0 : ℝ)} (by linarith [hδ]))
      _ = 2 + (ε : ℝ≥0∞) := by
          have hmul : 2 * (1 + δ) = 2 + (ε : ℝ) := by dsimp [δ]; ring
          rw [zero_add, hmul, ENNReal.ofReal_add (by norm_num) hεR.le, ENNReal.ofReal_coe_nnreal]
          norm_num
  have hμP : hausdorffOuterMeasure ℝ P = 2 := le_antisymm hμP_le hμP_ge
  have hAu : ¬ A.Countable := by
    intro hc
    have hvol : MeasureTheory.volume A = 0 := hc.measure_zero MeasureTheory.volume
    rw [Real.volume_Ioo] at hvol
    norm_num at hvol
  have himg_unc : ¬ (Set.singleton '' A).Countable := not_countable_image_singleton hAu
  have hPu : ¬ P.Countable := fun hc ↦ himg_unc (hc.mono himg_sub_P)
  have hball_unc : ¬ (hausdorffBall {(0 : ℝ)} 1).Countable :=
    fun hc ↦ himg_unc (hc.mono himg_sub_ball)
  have htotA : metricTotality A = .omega 2 := by
    rw [metricTotality_of_uncountable hAu, hmA]
    rfl
  have htotP : hausdorffTotality P = .omega 2 := by
    rw [hausdorffTotality_of_uncountable hPu, hμP]
    rfl
  have htot_ball : hausdorffTotality (hausdorffBall {(0 : ℝ)} 1) = .omega 2 := by
    rw [hausdorffTotality_of_uncountable hball_unc, hμ_ball]
    rfl
  exact ⟨hmA, hμP, htotA, htotP, htotA.trans htotP.symm, hball_sub, hμ_ball, htot_ball⟩

/-! ### CH Cardinality Preservation for `metricTotality` on `ℝ` (Section 3 Commentary, line 251) -/

/-- Under the Continuum Hypothesis (`Cardinal.ContinuumHypothesis`), any two subsets of `ℝ` with
equal `metricTotality` have the same cardinality (`Nonempty (A ≃ B)`) (Section 3 Commentary,
line 251). -/
theorem metricTotality_real_eq_imp_equiv (hch : Cardinal.ContinuumHypothesis) {A B : Set ℝ}
    (h : metricTotality A = metricTotality B) : Nonempty (A ≃ B) := by
  have hreal : Cardinal.mk ℝ = Cardinal.aleph 1 := by
    rw [Cardinal.mk_real, Cardinal.continuumHypothesis_iff.mp hch]
  have huncount_card : ∀ T : Set ℝ, ¬ T.Countable → Cardinal.mk T = Cardinal.aleph 1 := by
    intro T hTu
    refine le_antisymm ?_ ?_
    · rw [← hreal]
      exact Cardinal.mk_set_le T
    · rw [Cardinal.aleph_one_le_iff, Cardinal.aleph0_lt_mk_iff]
      exact ⟨fun hc ↦ hTu (Set.countable_coe_iff.mp hc)⟩
  have count_inf_card : ∀ T : Set ℝ, T.Infinite → T.Countable →
      Cardinal.mk T = Cardinal.aleph0 := by
    intro T hTinf hTc
    have : Infinite T := hTinf.to_subtype
    exact le_antisymm (Cardinal.le_aleph0_iff_set_countable.mpr hTc) (Cardinal.aleph0_le_mk T)
  have fin_card : ∀ T : Set ℝ, T.Finite → Cardinal.mk T = (T.ncard : Cardinal.{0}) := by
    intro T hTf
    have : Fintype T := hTf.fintype
    rw [Cardinal.mk_fintype, Set.ncard_eq_toFinset_card' T]
    simp
  rw [← Cardinal.eq]
  by_cases hAf : A.Finite <;> by_cases hBf : B.Finite
  · rw [metricTotality_of_finite hAf, metricTotality_of_finite hBf,
      TotalityVal.fin.injEq] at h
    rw [fin_card A hAf, fin_card B hBf, h]
  · rw [metricTotality_of_finite hAf] at h
    by_cases hBc : B.Countable
    · rw [metricTotality_of_countable_infinite hBf hBc] at h
      cases h
    · rw [metricTotality_of_uncountable hBc] at h
      cases h
  · rw [metricTotality_of_finite hBf] at h
    by_cases hAc : A.Countable
    · rw [metricTotality_of_countable_infinite hAf hAc] at h
      cases h
    · rw [metricTotality_of_uncountable hAc] at h
      cases h
  · by_cases hAc : A.Countable <;> by_cases hBc : B.Countable
    · rw [count_inf_card A hAf hAc, count_inf_card B hBf hBc]
    · rw [metricTotality_of_countable_infinite hAf hAc, metricTotality_of_uncountable hBc,
        TotalityVal.omega.injEq] at h
      exact ((neg_one_lt_coe_ennreal _).ne h).elim
    · rw [metricTotality_of_uncountable hAc, metricTotality_of_countable_infinite hBf hBc,
        TotalityVal.omega.injEq] at h
      exact ((neg_one_lt_coe_ennreal _).ne' h).elim
    · rw [huncount_card A hAc, huncount_card B hBc]

/-- Under `¬ Cardinal.ContinuumHypothesis`, equal `metricTotality` on `ℝ` does not preserve
cardinality: embedding `(Cardinal.aleph 1).out` into `cantorSet` yields sets `A, B ⊆ ℝ` with
`metricTotality A = metricTotality B = Ω_0` yet `IsEmpty (A ≃ B)`. -/
theorem not_metricTotality_real_imp_equiv_of_not_ch (hnch : ¬ Cardinal.ContinuumHypothesis) :
    ∃ A B : Set ℝ, metricTotality A = metricTotality B ∧ IsEmpty (A ≃ B) := by
  have h1_lt : Cardinal.aleph 1 < Cardinal.continuum.{0} := by
    refine lt_of_le_of_ne (Cardinal.aleph_one_le_iff.mpr Cardinal.aleph0_lt_continuum) ?_
    intro heq
    exact hnch (Cardinal.continuumHypothesis_iff.mpr heq.symm)
  have hcantor_card : Cardinal.mk cantorSet = Cardinal.continuum.{0} := by
    rw [Cardinal.mk_congr cantorSetEquivNatToBool, Cardinal.mk_pi]
    simp only [Cardinal.prod_const, Cardinal.mk_fintype, Fintype.card_bool, Nat.cast_ofNat,
      Cardinal.mk_denumerable, Cardinal.lift_id, Cardinal.two_power_aleph0]
  have hle : Cardinal.mk ((Cardinal.aleph 1 : Cardinal.{0}).out) ≤ Cardinal.mk cantorSet := by
    rw [Cardinal.mk_out, hcantor_card]
    exact h1_lt.le
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hle
  let g : (Cardinal.aleph 1 : Cardinal.{0}).out → ℝ := Subtype.val ∘ e
  have hg : Function.Injective g := Subtype.val_injective.comp e.injective
  let A : Set ℝ := Set.range g
  have hA_sub : A ⊆ cantorSet := by
    rintro _ ⟨y, rfl⟩
    exact (e y).2
  have hA_card : Cardinal.mk A = Cardinal.aleph 1 := by
    dsimp only [A]
    rw [Cardinal.mk_range_eq g hg, Cardinal.mk_out]
  have hAu : ¬ A.Countable := by
    intro hc
    have hle0 : Cardinal.mk A ≤ Cardinal.aleph0 := Cardinal.le_aleph0_iff_set_countable.mpr hc
    rw [hA_card] at hle0
    exact not_lt_of_ge hle0 Cardinal.aleph0_lt_aleph_one
  have hmA : metricOuterMeasure ℝ A = 0 :=
    le_antisymm (((metricOuterMeasure ℝ).mono hA_sub).trans_eq metricOuterMeasure_cantorSet)
      zero_le
  refine ⟨A, cantorSet, ?_, ?_⟩
  · rw [metricTotality_of_uncountable hAu, hmA, metricTotality_natCast_lt_cantorSet.2.1,
      EReal.coe_ennreal_zero]
  · refine ⟨fun eqv ↦ h1_lt.ne ?_⟩
    rw [← hA_card, Cardinal.mk_congr eqv, hcantor_card]

/-- Cardinality preservation for `metricTotality` on `ℝ` holds for all `A, B : Set ℝ` if and
only if the Continuum Hypothesis holds (Section 3 Commentary, line 251). -/
theorem metricTotality_real_eq_iff_equiv_iff_ch :
    (∀ A B : Set ℝ, metricTotality A = metricTotality B → Nonempty (A ≃ B)) ↔
      Cardinal.ContinuumHypothesis := by
  refine ⟨fun h ↦ ?_, fun hch _ _ hAB ↦ metricTotality_real_eq_imp_equiv hch hAB⟩
  by_contra hnch
  obtain ⟨A, B, hAB, hempty⟩ := not_metricTotality_real_imp_equiv_of_not_ch hnch
  obtain ⟨eqv⟩ := h A B hAB
  exact hempty.false eqv

/-! ### Strategic Totality Pairs for Real Normed Spaces (Section 3 Commentary, line 253) -/

private theorem metricOuterMeasure_smul_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} (hu : ‖u‖ = 1) {φ : StrongDual ℝ E} (hφ_norm : ‖φ‖ = 1) (hφ_u : φ u = 1)
    (A : Set ℝ) :
    metricOuterMeasure E ((· • u) '' A) = metricOuterMeasure ℝ A := by
  have hφ_smul : ∀ x : ℝ, φ (x • u) = x := fun x ↦ by
    rw [map_smul, hφ_u, smul_eq_mul, mul_one]
  have hedist_smul : ∀ x y : ℝ, edist (x • u) (y • u) = edist x y := by
    intro x y
    rw [edist_dist, edist_dist, dist_eq_norm, ← sub_smul, norm_smul, hu, mul_one, Real.dist_eq,
      Real.norm_eq_abs]
  have hedist_φ : ∀ a b : E, edist (φ a) (φ b) ≤ edist a b := by
    intro a b
    rw [edist_dist, edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      dist (φ a) (φ b) = ‖φ a - φ b‖ := by rw [Real.dist_eq, Real.norm_eq_abs]
      _ = ‖φ (a - b)‖ := by rw [← map_sub]
      _ ≤ ‖φ‖ * ‖a - b‖ := φ.le_opNorm (a - b)
      _ = dist a b := by rw [hφ_norm, one_mul, dist_eq_norm]
  refine le_antisymm ?_ ?_
  · rw [metricOuterMeasure_apply]
    refine le_iInf fun t ↦ le_iInf fun hcov ↦ ?_
    have hcov' : (· • u) '' A ⊆ ⋃ n, (· • u) '' (t n) := by
      rw [← Set.image_iUnion]
      exact Set.image_mono hcov
    calc
      metricOuterMeasure E ((· • u) '' A)
        ≤ metricOuterMeasure E (⋃ n, (· • u) '' (t n)) := (metricOuterMeasure E).mono hcov'
      _ ≤ ∑' n, metricOuterMeasure E ((· • u) '' (t n)) := measure_iUnion_le _
      _ ≤ ∑' n, ballDiameterPremeasure ℝ (t n) := by
          refine tsum_le_tsum fun n ↦ ?_
          rcases eq_or_ne (t n) ∅ with hemp | hne
          · simp only [hemp, Set.image_empty, measure_empty, ballDiameterPremeasure_empty, le_refl]
          · refine le_ballDiameterPremeasure_of_nonempty_of_eball_imp ℝ hne fun x r hr hball ↦ ?_
            have hsub_eball :
                (· • u) '' (t n) ⊆ Metric.eball (x • u) (ENNReal.ofReal r) := by
              rintro _ ⟨y, hy, rfl⟩
              rw [hball, Metric.mem_eball] at hy
              rw [Metric.mem_eball, hedist_smul]
              exact hy
            exact ((metricOuterMeasure E).mono hsub_eball).trans
              (metricOuterMeasure_eball_le (x • u) hr)
  · rw [metricOuterMeasure_apply]
    refine le_iInf fun t ↦ le_iInf fun hcov ↦ ?_
    have hcov' : A ⊆ ⋃ n, (fun x : ℝ ↦ x • u) ⁻¹' (t n) := by
      intro x hx
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hcov ⟨x, hx, rfl⟩)
      exact Set.mem_iUnion.mpr ⟨n, hn⟩
    calc
      metricOuterMeasure ℝ A
        ≤ metricOuterMeasure ℝ (⋃ n, (fun x : ℝ ↦ x • u) ⁻¹' (t n)) :=
          (metricOuterMeasure ℝ).mono hcov'
      _ ≤ ∑' n, metricOuterMeasure ℝ ((fun x : ℝ ↦ x • u) ⁻¹' (t n)) := measure_iUnion_le _
      _ ≤ ∑' n, ballDiameterPremeasure E (t n) := by
          refine tsum_le_tsum fun n ↦ ?_
          rcases eq_or_ne (t n) ∅ with hemp | hne
          · simp only [hemp, Set.preimage_empty, measure_empty, ballDiameterPremeasure_empty,
              le_refl]
          · refine le_ballDiameterPremeasure_of_nonempty_of_eball_imp E hne fun z r hr hball ↦ ?_
            have hsub_eball :
                (fun x : ℝ ↦ x • u) ⁻¹' (t n) ⊆ Metric.eball (φ z) (ENNReal.ofReal r) := by
              intro x hx
              rw [Set.mem_preimage, hball, Metric.mem_eball] at hx
              rw [Metric.mem_eball]
              calc
                edist x (φ z) = edist (φ (x • u)) (φ z) := by rw [hφ_smul x]
                _ ≤ edist (x • u) z := hedist_φ (x • u) z
                _ < ENNReal.ofReal r := hx
            exact ((metricOuterMeasure ℝ).mono hsub_eball).trans
              (metricOuterMeasure_eball_le (φ z) hr)

private theorem metricOuterMeasure_normedSpace_surjective (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∀ s : ℝ≥0∞, ∃ B : Set E, ¬ B.Countable ∧ metricOuterMeasure E B = s := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let u : E := ‖v₀‖⁻¹ • v₀
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v₀)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
  obtain ⟨φ, hφ_norm, hφ_u⟩ := exists_dual_vector ℝ u (by rw [hu]; exact one_ne_zero)
  have hφ_u' : φ u = 1 := by simpa [hu] using hφ_u
  intro s
  obtain ⟨A, hAu, hAs⟩ := metricOuterMeasure_real_surjective s
  refine ⟨(· • u) '' A, ?_, ?_⟩
  · intro hc
    have hsub : A ⊆ φ '' ((· • u) '' A) := by
      intro x hx
      refine ⟨x • u, ⟨x, hx, rfl⟩, ?_⟩
      rw [map_smul, hφ_u', smul_eq_mul, mul_one]
    exact hAu ((hc.image φ).mono hsub)
  · rw [metricOuterMeasure_smul_unit hu hφ_norm hφ_u', hAs]

/-- **Section 3 Commentary iterated power-space theorem** for an arbitrary nontrivial real normed
space `E` (including Hilbert and Banach spaces such as `L²(ℝ)`, line 253): for every `n : ℕ`,
`IterPower n E` and `Set (IterPower n E)` form a strategic totality pair with
`metricTotality Set.univ = .omega ⊤ = hausdorffTotality Set.univ`. -/
theorem strategicTotalityPair_iterPower_normedSpace (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] (n : ℕ) :
    IsStrategicTotalityPair (metricTotality (X := IterPower n E))
        (hausdorffTotality (X := IterPower n E)) ∧
      metricTotality (Set.univ : Set (IterPower n E)) = .omega ⊤ ∧
      hausdorffTotality (Set.univ : Set (Set (IterPower n E))) = .omega ⊤ :=
  strategicTotalityPair_iterPower_of_surjective_base E
    (metricOuterMeasure_normedSpace_surjective E) n

/-- **Theorem 1** (and Section 3 Commentary full-space equality) for any nontrivial real normed
space `E` (`n = 0` specialization of `strategicTotalityPair_iterPower_normedSpace`): the metric
outer measure `m` and Hausdorff metric outer measure `μ` form a strategic totality pair on
`(Set E, Set (Set E))`, with `|E| = Ω_∞ = |ℙ(E)|`. -/
theorem strategicTotalityPair_normedSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] :
    IsStrategicTotalityPair (metricTotality (X := E)) (hausdorffTotality (X := E)) ∧
      metricTotality (Set.univ : Set E) = .omega ⊤ ∧
      hausdorffTotality (Set.univ : Set (Set E)) = .omega ⊤ :=
  strategicTotalityPair_iterPower_normedSpace E 0

end Papers.arxiv_2512_09940
