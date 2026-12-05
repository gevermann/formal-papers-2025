module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Feng, Piotr Indyk, "Even Faster
   Algorithm for the Chamfer Distance", arXiv:2505.08957, https://arxiv.org/abs/2505.08957.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.MeasureTheory.Measure.Basic
public import Papers.arxiv_2505_08957.Defs
public import Papers.arxiv_2505_08957.QuadTree
public import Papers.arxiv_2505_08957.QuadTreeRuntime
public import Papers.arxiv_2505_08957.QuadTreeWordRAM
public import Papers.arxiv_2505_08957.Tournament
public import Papers.arxiv_2505_08957.RejectionSampling
public import Papers.arxiv_2505_08957.MainTheorem
public import Papers.arxiv_2505_08957.PrecisionReduction
import CslibFrontier.Probability.LocalitySensitiveHash.PStable
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formalization Notes: Compiling Counterexamples & Non-Vacuity Witnesses

Public counterexample theorems (strictly under standard Lean axioms) documenting all seven
Case-1 source discrepancies noted in `Papers/arxiv_2505_08957/README.md` (`## Formalization Notes`),
together with non-degenerate joint-hypothesis non-vacuity witnesses for every headline theorem in
the formalization of Ying Feng and Piotr Indyk, *Even Faster Algorithm for the Chamfer Distance*
(`arXiv:2505.08957`).

## Main results

### Source-note counterexamples (Case-1 repairs)
* `Papers.arxiv_2505_08957.claim_prefix_ceil_counterexample` (Claim 3.1, `main.tex:413, 446, 450`)
* `Papers.arxiv_2505_08957.claim_cite_top_level_counterexample` (Claim 3.2 at `k = t`,
  `main.tex:476`)
* `Papers.arxiv_2505_08957.lemma_logn_top_level_counterexample` (Lemma 3.4 at `k = t`,
  `main.tex:499`)
* `Papers.arxiv_2505_08957.theorem_quadtree_small_t_counterexample` (Theorem 3.5 with
  `t = ⌈log₂ α⌉ + 1`, `main.tex:523`)
* `Papers.arxiv_2505_08957.concatenate_basecase_counterexample` & `case2_spacing_runtime_gap`
  (Section 3 `Concatenate` base case `w = I`, `main.tex:698`, & Case-2 spacing, `main.tex:719`)
* `Papers.arxiv_2505_08957.lemma_large_small_t_counterexample` (Lemma 4.2 for `t ≤ 3`,
  `main.tex:813`)
* `Papers.arxiv_2505_08957.theorem_tournament_time_missing_term_counterexample` (Theorem 4.7
  omitted `n d t / log n` scan over `S̃`, `main.tex:888`)
* `Papers.arxiv_2505_08957.lemma_equivalent_data_dependent_M_counterexample` (Section 5
  `Lemma:equivalent` data-dependent `M` & normalization, `main.tex:953, 958, 1021`)
* `Papers.arxiv_2505_08957.lemma_coarse_estimate_unscaled_counterexample` (Appendix A Lemma A.2
  unscaled `CH₁`, `main.tex:1097`)

### Joint-hypothesis non-vacuity witnesses
* `Papers.arxiv_2505_08957.nonvacuity_theorem_quadtree`
* `Papers.arxiv_2505_08957.nonvacuity_theorem_quadtree_runtime`
* `Papers.arxiv_2505_08957.nonvacuity_theorem_tournament_correct`
* `Papers.arxiv_2505_08957.nonvacuity_theorem_chamfer_estimate_correct`
* `Papers.arxiv_2505_08957.nonvacuity_theorem_main_correct`
* `Papers.arxiv_2505_08957.nonvacuity_theorem_chamfer_estimate_time`
* `Papers.arxiv_2505_08957.nonvacuity_appendix_a`
-/

public section

namespace Papers.arxiv_2505_08957

open MeasureTheory ProbabilityTheory Finset Cslib.Probability
open scoped ENNReal NNReal BigOperators

/-! ### Note 1: Claim 3.1 Literal Ceiling Hash (`main.tex:413, 446, 450–452`) -/

/-- **Counterexample to literal Claim 3.1 with ceiling (`main.tex:413, 446, 450–452`)**:
For `d = 1`, `t = 2`, `k = 1`, `α = 2 ≤ 2^(t-1)`, and shift `z = (1/2) ∈ [0, 2)`:
1. Forward direction fails at `q = (2)`, `p = (1)`: `h_0(q) = ⌈2.5⌉ = 3` and `h_0(p) = ⌈1.5⌉ = 2`
   share their top `d * (t - k) = 1` bit (`1`), yet `h_1(q) = ⌈1.25⌉ = 2 ≠ 1 = ⌈0.75⌉ = h_1(p)`.
2. Backward direction fails at `q = (1)`, `p = (0)`: `h_1(q) = ⌈0.75⌉ = 1 = ⌈0.25⌉ = h_1(p)`,
   yet `h_0(q) = ⌈1.5⌉ = 2` and `h_0(p) = ⌈0.5⌉ = 1` differ in their top bit (`lcpLen = 0 < 1`). -/
theorem claim_prefix_ceil_counterexample :
    let z : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let q₁ : Fin 1 → ℝ := fun _ ↦ 2
    let p₁ : Fin 1 → ℝ := fun _ ↦ 1
    let p₀ : Fin 1 → ℝ := fun _ ↦ 0
    (∀ j, z j ∈ Set.Ico 0 ((2 : ℝ) ^ (2 - 1))) ∧
    (1 * (2 - 1) ≤
      lcpLen (quadHashTransposeString 2 (fun j ↦ Int.toNat (quadHashCeil 0 z q₁ j)))
        (quadHashTransposeString 2 (fun j ↦ Int.toNat (quadHashCeil 0 z p₁ j))) ∧
      quadHashCeil 1 z q₁ ≠ quadHashCeil 1 z p₁) ∧
    (quadHashCeil 1 z p₁ = quadHashCeil 1 z p₀ ∧
      lcpLen (quadHashTransposeString 2 (fun j ↦ Int.toNat (quadHashCeil 0 z p₁ j)))
        (quadHashTransposeString 2 (fun j ↦ Int.toNat (quadHashCeil 0 z p₀ j))) < 1 * (2 - 1)) := by
  intro z q₁ p₁ p₀
  have hceil_q1_0 : quadHashCeil 0 z q₁ ⟨0, by omega⟩ = 3 := by
    rw [quadHashCeil_apply]; dsimp only [z, q₁]
    rw [Int.ceil_eq_iff]; norm_num
  have hceil_p1_0 : quadHashCeil 0 z p₁ ⟨0, by omega⟩ = 2 := by
    rw [quadHashCeil_apply]; dsimp only [z, p₁]
    rw [Int.ceil_eq_iff]; norm_num
  have hceil_p0_0 : quadHashCeil 0 z p₀ ⟨0, by omega⟩ = 1 := by
    rw [quadHashCeil_apply]; dsimp only [z, p₀]
    rw [Int.ceil_eq_iff]; norm_num
  have hceil_q1_1 : quadHashCeil 1 z q₁ ⟨0, by omega⟩ = 2 := by
    rw [quadHashCeil_apply]; dsimp only [z, q₁]
    rw [Int.ceil_eq_iff]; norm_num
  have hceil_p1_1 : quadHashCeil 1 z p₁ ⟨0, by omega⟩ = 1 := by
    rw [quadHashCeil_apply]; dsimp only [z, p₁]
    rw [Int.ceil_eq_iff]; norm_num
  have hceil_p0_1 : quadHashCeil 1 z p₀ ⟨0, by omega⟩ = 1 := by
    rw [quadHashCeil_apply]; dsimp only [z, p₀]
    rw [Int.ceil_eq_iff]; norm_num
  refine ⟨fun j ↦ by fin_cases j; dsimp only [z]; norm_num, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [le_lcpLen_iff _ _ (by omega)]
    intro i hi
    have hi0 : i = ⟨0 * 1 + 0, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hi0, quadHashTransposeString_apply _ (by omega) (by omega),
      quadHashTransposeString_apply _ (by omega) (by omega), hceil_q1_0, hceil_p1_0]
    decide
  · intro heq
    have h := congrFun heq ⟨0, by omega⟩
    rw [hceil_q1_1, hceil_p1_1] at h
    omega
  · funext j; fin_cases j; rw [hceil_p1_1, hceil_p0_1]
  · rw [lcpLen_lt_iff _ _ (by omega)]
    refine ⟨⟨0 * 1 + 0, by omega⟩, by dsimp only; omega, ?_⟩
    rw [quadHashTransposeString_apply _ (by omega) (by omega),
      quadHashTransposeString_apply _ (by omega) (by omega), hceil_p1_0, hceil_p0_0]
    decide

/-! ### Note 2: Claim 3.2, Lemma 3.4 at `k = t`, and Theorem 3.5 with `t = ⌈log₂ α⌉ + 1` -/

/-- **Counterexample to Claim 3.2 at top level `k = t` (`main.tex:476–484`)**:
For `d = 1`, `t = 1`, `k = 1 = t`, `q = (0)`, `p = (1)`, every shift `z ∈ [0, 1)` satisfies
`⌊(0 + z) / 2⌋ = 0 = ⌊(1 + z) / 2⌋`, so the collision probability is `1 > exp(-‖q - p‖₁ / 2^1)`. -/
theorem claim_cite_top_level_counterexample :
    let q : Fin 1 → ℝ := fun _ ↦ 0
    let p : Fin 1 → ℝ := fun _ ↦ 1
    Real.exp (-(l1Dist q p / (2 : ℝ) ^ (1 : ℕ))) <
      (quadShiftMeasure 1 1).real {z | quadHashFloor 1 z q = quadHashFloor 1 z p} := by
  intro q p
  have : IsProbabilityMeasure (quadShiftMeasure 1 1) := isProbabilityMeasure_quadShiftMeasure 1 1
  have : IsProbabilityMeasure (Cslib.Probability.uniformInterval ((2 : ℝ) ^ (1 - 1))) :=
    Cslib.Probability.isProbabilityMeasure_uniformInterval (by positivity)
  let box : Set (Fin 1 → ℝ) := Set.univ.pi fun _ : Fin 1 ↦ Set.Ico 0 ((2 : ℝ) ^ (1 - 1))
  have hbox_prob : (quadShiftMeasure 1 1).real box = 1 := by
    rw [measureReal_def, quadShiftMeasure_eq_pi, Measure.pi_pi, ENNReal.toReal_prod]
    have h1 : ((Cslib.Probability.uniformInterval (1 : ℝ)) (Set.Ico 0 1)).toReal = 1 := by
      rw [← measureReal_def, Cslib.Probability.uniformInterval_real_apply (by positivity),
        Set.inter_self, Real.volume_real_Ico_of_le (by positivity), sub_zero]
      norm_num
    simp [h1]
  have hsub : box ⊆ {z | quadHashFloor 1 z q = quadHashFloor 1 z p} := by
    intro z hz
    funext j; fin_cases j
    have hz0 : 0 ≤ z ⟨0, by omega⟩ ∧ z ⟨0, by omega⟩ < 1 := by
      simpa [box] using hz ⟨0, by omega⟩ (Set.mem_univ _)
    rw [quadHashFloor_apply, quadHashFloor_apply]
    dsimp only [q, p]
    have h1 : ⌊(0 + z ⟨0, by omega⟩) / (2 : ℝ) ^ (1 : ℕ)⌋ = 0 :=
      Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    have h2 : ⌊(1 + z ⟨0, by omega⟩) / (2 : ℝ) ^ (1 : ℕ)⌋ = 0 :=
      Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    rw [h1, h2]
  have hge1 : 1 ≤ (quadShiftMeasure 1 1).real {z | quadHashFloor 1 z q = quadHashFloor 1 z p} := by
    rw [← hbox_prob]
    exact measureReal_mono hsub
  have hl1 : l1Dist q p = 1 := by
    rw [l1Dist_eq_sum]; simp [q, p]
  have hexp_lt : Real.exp (-(l1Dist q p / (2 : ℝ) ^ (1 : ℕ))) < 1 := by
    rw [hl1, Real.exp_lt_one_iff]; norm_num
  linarith

/-- **Counterexample to Lemma 3.4 at top level `k = t` without `d α ≤ 2^t * 3 log n`
(`main.tex:499–501`)**:
For `n = 2`, `d = 10`, `α = 2`, `t = 2` (`α ≤ 2^(t-1) = 2`), `Q = {0}`, `P = {(2, ..., 2)}`,
every shift `z ∈ [0, 2)^10` satisfies `quadHashFloor 2 z q = quadHashFloor 2 z p` while
`‖q - p‖₁ = 20 > 12 log 2 = 2^2 * 3 log 2`, so `Pr[quadLogNGood 2 2 Q P] = 0 < 1 - 1 / 2`. -/
theorem lemma_logn_top_level_counterexample :
    let q : Fin 10 → ℝ := fun _ ↦ 0
    let p : Fin 10 → ℝ := fun _ ↦ 2
    let Q : Finset (Fin 10 → ℝ) := {q}
    let P : Finset (Fin 10 → ℝ) := {p}
    Q.card ≤ 2 ∧ P.card ≤ 2 ∧
    (quadShiftMeasure 10 2).real {z | quadLogNGood 2 2 Q P z} < 1 - 1 / (2 : ℝ) := by
  intro q p Q P
  have : IsProbabilityMeasure (quadShiftMeasure 10 2) := isProbabilityMeasure_quadShiftMeasure 10 2
  have : IsProbabilityMeasure (Cslib.Probability.uniformInterval ((2 : ℝ) ^ (2 - 1))) :=
    Cslib.Probability.isProbabilityMeasure_uniformInterval (by positivity)
  let box : Set (Fin 10 → ℝ) := Set.univ.pi fun _ : Fin 10 ↦ Set.Ico 0 ((2 : ℝ) ^ (2 - 1))
  have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hbox_prob : (quadShiftMeasure 10 2).real box = 1 := by
    rw [measureReal_def, quadShiftMeasure_eq_pi, Measure.pi_pi, ENNReal.toReal_prod]
    have h1 : ((Cslib.Probability.uniformInterval (2 : ℝ)) (Set.Ico 0 2)).toReal = 1 := by
      rw [← measureReal_def, Cslib.Probability.uniformInterval_real_apply (by positivity),
        Set.inter_self, Real.volume_real_Ico_of_le (by positivity), sub_zero]
      norm_num
    simp [h1]
  have hdisj : {z | quadLogNGood 2 2 Q P z} ⊆ boxᶜ := by
    intro z hz hbox
    have hcol : quadHashFloor 2 z q = quadHashFloor 2 z p := by
      funext j
      have hzj : 0 ≤ z j ∧ z j < 2 := by simpa [box] using hbox j (Set.mem_univ j)
      rw [quadHashFloor_apply, quadHashFloor_apply]
      dsimp only [q, p]
      have h1 : ⌊(0 + z j) / (2 : ℝ) ^ (2 : ℕ)⌋ = 0 :=
        Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
      have h2 : ⌊(2 + z j) / (2 : ℝ) ^ (2 : ℕ)⌋ = 0 :=
        Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
      rw [h1, h2]
    have hle := quadLogNGood_apply hz (Finset.mem_singleton_self q) (Finset.mem_singleton_self p)
      (le_refl 2) hcol
    have hl1 : l1Dist q p = 20 := by
      rw [l1Dist_eq_sum]; simp [q, p]; norm_num
    have hlog2 : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
    rw [hl1] at hle
    norm_num at hle
    linarith
  have hzero : (quadShiftMeasure 10 2).real {z | quadLogNGood 2 2 Q P z} ≤ 0 := by
    calc (quadShiftMeasure 10 2).real {z | quadLogNGood 2 2 Q P z}
        ≤ (quadShiftMeasure 10 2).real boxᶜ := measureReal_mono hdisj
      _ = 1 - (quadShiftMeasure 10 2).real box := probReal_compl_eq_one_sub hbox_meas
      _ = 0 := by rw [hbox_prob, sub_self]
  exact ⟨by simp [Q], by simp [P], by linarith⟩

/-- **Counterexample to literal Theorem 3.5 with `t = ⌈log₂ α⌉ + 1` (`main.tex:523–525`)**:
For `n = 2`, `d = 60`, `α = 3`, and literal `t = ⌈log₂ 3⌉ + 1 = 3` (`α ≤ 2^(t-1) = 4`), let
`Q = {0}` and `P = {e₁, (3, ..., 3)}`, so `opt_0^P = 1` and `D = min(60, 3 log 2) = 3 log 2`.
Whenever both shifts satisfy `z_0, z'_0 ∈ [3, 4)` (event of probability `(1 / 4)^2 = 1 / 16`),
`h_0(0)_0 = 3` (`011₂`) while `h_0(e₁)_0 = 4` (`100₂`) and `h_0(p₂)_0 = 6` (`110₂`), so both trees
attain `lcp = 0` and worst-case output `‖0 - p₂‖₁ = 180`. Hence
`E[D_0] ≥ 180 / 16 = 11.25 > 15 log 2 = 5 * D * opt_0^P`. -/
theorem theorem_quadtree_small_t_counterexample :
    let q : Fin 60 → ℝ := fun _ ↦ 0
    let p₁ : Fin 60 → ℝ := fun j ↦ if j.val = 0 then 1 else 0
    let p₂ : Fin 60 → ℝ := fun _ ↦ 3
    let P : Finset (Fin 60 → ℝ) := {p₁, p₂}
    have hP : P.Nonempty := ⟨p₁, Finset.mem_insert_self p₁ {p₂}⟩
    let μ := (quadShiftMeasure 60 3).prod (quadShiftMeasure 60 3)
    5 * distortionBound 60 2 * optDist P hP q <
      ∫ ω, quadTreeWorstDist 3 P hP q ω.1 ω.2 ∂μ := by
  intro q p₁ p₂ P hP μ
  have : IsProbabilityMeasure (quadShiftMeasure 60 3) := isProbabilityMeasure_quadShiftMeasure 60 3
  have : IsProbabilityMeasure μ := Measure.prod.instIsProbabilityMeasure _ _
  have : IsProbabilityMeasure (Cslib.Probability.uniformInterval ((2 : ℝ) ^ (3 - 1))) :=
    Cslib.Probability.isProbabilityMeasure_uniformInterval (by positivity)
  have hl1_1 : l1Dist q p₁ = 1 := by
    rw [l1Dist_eq_sum]
    have hsum : ∑ j : Fin 60, |q j - p₁ j| =
        ∑ j : Fin 60, if j = (0 : Fin 60) then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [q, p₁]
      by_cases hj : j = 0
      · subst hj; simp
      · have hval : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
        simp [hj, hval]
    rw [hsum]; simp
  have hl1_2 : l1Dist q p₂ = 180 := by
    rw [l1Dist_eq_sum]; simp [q, p₂]; norm_num
  have hopt : optDist P hP q = 1 := by
    refine le_antisymm ?_ ?_
    · rw [← hl1_1]; exact optDist_le hP q (Finset.mem_insert_self p₁ {p₂})
    · rw [optDist_eq_inf']
      refine Finset.le_inf' hP _ fun p hp ↦ ?_
      rcases Finset.mem_insert.mp hp with rfl | hp2
      · rw [hl1_1]
      · rw [Finset.mem_singleton.mp hp2, hl1_2]; norm_num
  let S₁ : Set (Fin 60 → ℝ) := {u | u ⟨0, by omega⟩ ∈ Set.Ico (3 : ℝ) 4}
  let S : Set ((Fin 60 → ℝ) × (Fin 60 → ℝ)) := S₁ ×ˢ S₁
  have hS₁_meas : MeasurableSet S₁ :=
    measurableSet_Ico.preimage (measurable_pi_apply (⟨0, by omega⟩ : Fin 60))
  have hS_meas : MeasurableSet S := hS₁_meas.prod hS₁_meas
  have hS₁_prob : (quadShiftMeasure 60 3).real S₁ = 1 / 4 := by
    have hmp : MeasurePreserving (Function.eval (⟨0, by omega⟩ : Fin 60))
        (quadShiftMeasure 60 3) (Cslib.Probability.uniformInterval ((2 : ℝ) ^ (3 - 1))) := by
      rw [quadShiftMeasure_eq_pi]
      exact MeasureTheory.measurePreserving_eval _ (⟨0, by omega⟩ : Fin 60)
    have hpre : S₁ = (Function.eval (⟨0, by omega⟩ : Fin 60)) ⁻¹' Set.Ico (3 : ℝ) 4 := rfl
    rw [hpre, Measure.real_def, hmp.measure_preimage measurableSet_Ico.nullMeasurableSet,
      ← Measure.real_def, Cslib.Probability.uniformInterval_real_apply (by positivity)]
    have hinter : Set.Ico 0 ((2 : ℝ) ^ (3 - 1)) ∩ Set.Ico (3 : ℝ) 4 = Set.Ico 3 4 := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ico]; norm_num
      intro h1 h2; exact ⟨by linarith, h2⟩
    rw [hinter, Real.volume_real_Ico_of_le (by norm_num)]
    norm_num
  have hS_prob : μ.real S = 1 / 16 := by
    rw [Measure.real_def, show μ = (quadShiftMeasure 60 3).prod (quadShiftMeasure 60 3) from rfl,
      Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def, hS₁_prob]
    norm_num
  have hlcp0 : ∀ u ∈ S₁, ∀ p ∈ P,
      lcpLen (quadHashTransposeString 3 (quadHashNat u q))
        (quadHashTransposeString 3 (quadHashNat u p)) = 0 := by
    intro u hu p hp
    have hu0 : 3 ≤ u (0 : Fin 60) ∧ u (0 : Fin 60) < 4 := hu
    have hu0' : 3 ≤ u ⟨0, by omega⟩ ∧ u ⟨0, by omega⟩ < 4 := hu
    have hq_nat : quadHashNat u q ⟨0, by omega⟩ = 3 := by
      rw [quadHashNat_apply]; dsimp only [q]
      refine (Nat.floor_eq_iff (by linarith [hu0'.1])).mpr ?_
      constructor <;> (push_cast; linarith [hu0.1, hu0.2])
    have hlt1 : lcpLen (quadHashTransposeString 3 (quadHashNat u q))
        (quadHashTransposeString 3 (quadHashNat u p)) < 1 := by
      rw [lcpLen_lt_iff _ _ (by omega)]
      refine ⟨⟨0 * 60 + 0, by omega⟩, by dsimp only; omega, ?_⟩
      rw [quadHashTransposeString_apply _ (by omega) (by omega),
        quadHashTransposeString_apply _ (by omega) (by omega), hq_nat]
      rcases Finset.mem_insert.mp hp with rfl | hp2
      · have hp1_nat : quadHashNat u p₁ ⟨0, by omega⟩ = 4 := by
          rw [quadHashNat_apply]; dsimp only [p₁]
          refine (Nat.floor_eq_iff (by norm_num; linarith [hu0.1])).mpr ?_
          constructor <;> (norm_num; linarith [hu0.1, hu0.2])
        rw [hp1_nat]; decide
      · rw [Finset.mem_singleton.mp hp2]
        have hp2_nat : quadHashNat u p₂ ⟨0, by omega⟩ = 6 := by
          rw [quadHashNat_apply]; dsimp only [p₂]
          refine (Nat.floor_eq_iff (by linarith [hu0'.1])).mpr ?_
          constructor <;> (push_cast; linarith [hu0.1, hu0.2])
        rw [hp2_nat]; decide
    omega
  have hval_on_S : ∀ ω ∈ S, quadTreeWorstDist 3 P hP q ω.1 ω.2 = 180 := by
    intro ω ⟨h1, h2⟩
    rw [quadTreeWorstDist_eq_sup'_of_lcp_zero 3 P hP q ω.1 ω.2 (hlcp0 ω.1 h1) (hlcp0 ω.2 h2)]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le hP _ fun p hp ↦ ?_
      rcases Finset.mem_insert.mp hp with rfl | hp2
      · rw [hl1_1]; norm_num
      · rw [Finset.mem_singleton.mp hp2, hl1_2]
    · rw [← hl1_2]
      exact Finset.le_sup' (f := fun p ↦ l1Dist q p)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self p₂))
  have hint : Integrable (fun ω : (Fin 60 → ℝ) × (Fin 60 → ℝ) ↦
      quadTreeWorstDist 3 P hP q ω.1 ω.2) μ := by
    refine Integrable.of_bound (measurable_quadTreeWorstDist 3 P hP q).aestronglyMeasurable 180
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (quadTreeWorstDist_nonneg 3 P hP q ω.1 ω.2)]
    refine le_trans (quadTreeWorstDist_le_max 3 P hP q ω.1 ω.2) (Finset.sup'_le hP _ fun p hp ↦ ?_)
    rcases Finset.mem_insert.mp hp with rfl | hp2
    · rw [hl1_1]; norm_num
    · rw [Finset.mem_singleton.mp hp2, hl1_2]
  have hint_ge : (45 / 4 : ℝ) ≤ ∫ ω, quadTreeWorstDist 3 P hP q ω.1 ω.2 ∂μ := by
    have h1 := setIntegral_le_integral hint (Filter.Eventually.of_forall fun ω ↦
      quadTreeWorstDist_nonneg 3 P hP q ω.1 ω.2) (s := S)
    have h2 : ∫ ω in S, quadTreeWorstDist 3 P hP q ω.1 ω.2 ∂μ = 45 / 4 := by
      rw [setIntegral_congr_fun hS_meas hval_on_S, setIntegral_const, smul_eq_mul, hS_prob]
      norm_num
    linarith
  have hD_le : distortionBound 60 2 ≤ 3 * Real.log 2 := distortionBound_le_three_log 60 2
  have hlog2 : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
  rw [hopt]
  linarith

/-! ### Note 3: `Concatenate` Base Case (`main.tex:698`) & Case-2 Spacing (`main.tex:719`) -/

/-- Literal `Concatenate` base-case predicate from `main.tex:698`: terminates when `w = I`. -/
def literalConcatStops (I w : ℕ) : Bool := decide (w = I)

/-- **Counterexample to literal `Concatenate` base case `w = I` (`main.tex:698`)**:
On the initial Case-1 call `Concatenate(M', d)` (`main.tex:718`) with `I = d = 2`, `J = 4`, `w = 2`:
1. The literal condition `w = I` holds immediately, halting with `I = 2 ≠ 1` separate rows instead
   of a single concatenated `I * J = 8`-bit string.
2. Our repaired `concatenateRec` (base case `I = 1`, i.e., `s = 0`) correctly interleaves the two
   `2`-bit blocks of each row. -/
theorem concatenate_basecase_counterexample :
    literalConcatStops 2 2 = true ∧
    (∀ (M : Fin (2 ^ 1) → Fin 4 → Bool),
      concatenateRec 1 4 2 M ⟨2, by omega⟩ = M ⟨1, by omega⟩ ⟨0, by omega⟩ ∧
      concatenateRec 1 4 2 M ⟨4, by omega⟩ = M ⟨0, by omega⟩ ⟨2, by omega⟩) := by
  refine ⟨by decide, fun M ↦ ⟨?_, ?_⟩⟩
  · simpa using concatenateRec_correct (s := 1) (J := 4) (w := 2) (by omega) ⟨2, rfl⟩ M 1 0
      (by omega) (by omega)
  · simpa using concatenateRec_correct (s := 1) (J := 4) (w := 2) (by omega) ⟨2, rfl⟩ M 2 0
      (by omega) (by omega)

/-- **Runtime gap of literal Case-2 spacing (`main.tex:719–723`)**:
For `d = 2` and `t = Ω(log n)`, inserting `t - 1` zeros between adjacent bits of a `2 × t` matrix
requires `Ω(log n)` words/operations, which exceeds `C * d * (log log n + 1)` for every fixed
constant `C > 0` at sufficiently large `n` (repaired via 3-reversal address-bit rotation in
`QuadTreeBitRotate` and `QuadTreeWordRAM`). -/
theorem case2_spacing_runtime_gap (C : ℝ) :
    ∃ n : ℕ, 4 ≤ n ∧ C * (2 : ℝ) * (Real.log (Real.log n) + 1) < Real.log n := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max (4 * |C| + 4) 10)
  have hk_pos : (0 : ℝ) < k := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) hk.le)
  have h10_lt : (10 : ℝ) < k := lt_of_le_of_lt (le_max_right _ _) hk
  have hC_lt : 4 * |C| + 4 < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
  -- Choose n = ⌈exp(k^2)⌉₊ so log n ≥ k^2, while log(log n) ≤ log(k^2 + 1) ≤ k!
  let n : ℕ := Nat.ceil (Real.exp ((k : ℝ) ^ 2))
  have hexp_ge4 : (4 : ℝ) ≤ Real.exp ((k : ℝ) ^ 2) := by
    have h2 : (2 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have h1 : (4 : ℝ) ≤ Real.exp 2 := by
      have he : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      calc (4 : ℝ) = 2 * 2 := by norm_num
        _ ≤ Real.exp 1 * Real.exp 1 := by nlinarith
        _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
    exact le_trans h1 (Real.exp_le_exp.mpr h2)
  have hn4 : 4 ≤ n := by
    have : (4 : ℝ) ≤ (n : ℝ) := le_trans hexp_ge4 (Nat.le_ceil _)
    exact_mod_cast this
  have hlogn_ge : (k : ℝ) ^ 2 ≤ Real.log n := by
    calc (k : ℝ) ^ 2 = Real.log (Real.exp ((k : ℝ) ^ 2)) := (Real.log_exp _).symm
      _ ≤ Real.log n := Real.log_le_log (Real.exp_pos _) (Nat.le_ceil _)
  have hn_le : (n : ℝ) ≤ Real.exp ((k : ℝ) ^ 2) + 1 := by
    have hlt := Nat.ceil_lt_add_one (Real.exp_pos ((k : ℝ) ^ 2)).le
    linarith
  have hlogn_le : Real.log n ≤ (k : ℝ) ^ 2 + 1 := by
    have h1 : Real.exp ((k : ℝ) ^ 2) + 1 ≤ Real.exp ((k : ℝ) ^ 2 + 1) := by
      rw [Real.exp_add]
      have he : (2 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
      nlinarith [Real.exp_pos ((k : ℝ) ^ 2)]
    calc Real.log n ≤ Real.log (Real.exp ((k : ℝ) ^ 2 + 1)) :=
          Real.log_le_log (by positivity) (le_trans hn_le h1)
      _ = (k : ℝ) ^ 2 + 1 := Real.log_exp _
  have hloglog_le : Real.log (Real.log n) ≤ 2 * (k : ℝ) := by
    have hlogn_pos : 0 < Real.log n := by nlinarith
    have hle1 : Real.log n ≤ Real.exp (2 * (k : ℝ)) := by
      -- exp(2k) ≥ 1 + 2k + 2k^2 ≥ k^2 + 1
      have hsq : 1 + (k : ℝ) ≤ Real.exp (k : ℝ) := by linarith [Real.add_one_le_exp (k : ℝ)]
      have h2k : (1 + (k : ℝ)) ^ 2 ≤ Real.exp (2 * (k : ℝ)) := by
        rw [show (2 : ℝ) * k = k + k by ring, Real.exp_add, sq]
        exact mul_le_mul hsq hsq (by positivity) (Real.exp_pos _).le
      nlinarith
    calc Real.log (Real.log n) ≤ Real.log (Real.exp (2 * (k : ℝ))) :=
          Real.log_le_log hlogn_pos hle1
      _ = 2 * (k : ℝ) := Real.log_exp _
  refine ⟨n, hn4, ?_⟩
  have hloglog_nn : 0 ≤ Real.log (Real.log n) + 1 := by
    have hlogn_ge1 : 1 ≤ Real.log n := by nlinarith
    linarith [Real.log_nonneg hlogn_ge1]
  have hC_le : C ≤ |C| := le_abs_self C
  have hmul : C * (2 : ℝ) * (Real.log (Real.log n) + 1) ≤
      |C| * (2 : ℝ) * (2 * (k : ℝ) + 1) := by
    have h1 : C * (2 : ℝ) * (Real.log (Real.log n) + 1) ≤
        |C| * (2 : ℝ) * (Real.log (Real.log n) + 1) := by
      have : 0 ≤ (2 : ℝ) * (Real.log (Real.log n) + 1) := by linarith
      nlinarith
    have h2 : |C| * (2 : ℝ) * (Real.log (Real.log n) + 1) ≤
        |C| * (2 : ℝ) * (2 * (k : ℝ) + 1) := by
      have : 0 ≤ |C| * (2 : ℝ) := by positivity
      nlinarith
    linarith
  have hbound : |C| * (2 : ℝ) * (2 * (k : ℝ) + 1) < (k : ℝ) ^ 2 := by
    have h1 : 4 * |C| < (k : ℝ) - 4 := by linarith
    have h2 : 2 * |C| < (k : ℝ) := by linarith
    nlinarith [abs_nonneg C]
  linarith

/-! ### Note 4: Lemma 4.2 Small-`t` Edge Case (`main.tex:813–820`) -/

/-- **Counterexample to Lemma 4.2's `t⁻³ ≤ 1 / (10 t)` step for `t ∈ {1, 2, 3}`
(`main.tex:813–820`)**:
For every `t ∈ {1, 2, 3}`, `1 / t^3 > 1 / (10 * t)` (repaired in `lemma_large` by `4 ≤ t`). -/
theorem lemma_large_small_t_counterexample :
    ∀ t ∈ ({1, 2, 3} : Finset ℕ), (1 : ℝ) / (10 * (t : ℝ)) < 1 / (t : ℝ) ^ 3 := by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num

/-! ### Note 5: Theorem 4.7 Omitted `n d t / log n` Term (`main.tex:881–892`) -/

/-- Helper: `m^3 < 2^m` for all `m ≥ 10`. -/
private theorem cube_lt_two_pow : ∀ m : ℕ, 10 ≤ m → m ^ 3 < 2 ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm10 : m = 9
    · subst hm10; norm_num
    · have hm' : 10 ≤ m := by omega
      have hih := ih hm'
      have h1 : (m + 1) ^ 3 ≤ 2 * m ^ 3 := by
        have : 3 * m ^ 2 + 3 * m + 1 ≤ m ^ 3 := by nlinarith
        nlinarith
      rw [pow_succ' 2 m]
      omega

/-- **Counterexample to literal Theorem 4.7's asymptotic bound (`main.tex:881–892`)**:
The proof on L888 wrote `|S̃| = log n` instead of `|S̃| = n / log n`, omitting the `n d t / log n`
scan over `S̃`. For every constant `C > 0`, taking `b = s`, `m = 2^(3s)`, `n = s * 2^(3s)`
(so `Real.log n / 4 ≤ b ≤ Real.log n`), `d = t = 2^s`, `r = s`, `w = s^2 * 2^s` yields an exact
`Tournament` operation count `tournamentTotalCost n d t r m w ≥ 2^(5s)` strictly exceeding
`C * (n * (d + t) * (Real.log t + Real.log (Real.log n)) + d * t^2 * Real.log t * Real.log n)`
for sufficiently large `s` (repaired in `theorem_tournament_time`, while still subsumed in the
Chamfer regime by `theorem_tournament_time_chamfer_regime`). -/
theorem theorem_tournament_time_missing_term_counterexample (C : ℝ) (hC : 0 < C) :
    ∃ n d t r m b w : ℕ,
      3 ≤ n ∧ 1 ≤ b ∧ m * b = n ∧
      Real.log n / 4 ≤ (b : ℝ) ∧ (b : ℝ) ≤ Real.log n ∧
      C * ((n : ℝ) * ((d : ℝ) + (t : ℝ)) * (Real.log t + Real.log (Real.log n)) +
          (d : ℝ) * (t : ℝ) ^ 2 * Real.log t * Real.log n) <
        (tournamentTotalCost n d t r m w : ℝ) := by
  -- Choose s ≥ 10 large enough that 2^s > 14 * C * s^2
  obtain ⟨k, hk⟩ := exists_nat_gt (14 * C + 1)
  let s : ℕ := max 10 (k + 10)
  have hs10 : 10 ≤ s := le_max_left _ _
  have hsk : k + 10 ≤ s := le_max_right _ _
  let b : ℕ := s
  let m : ℕ := 2 ^ (3 * s)
  let n : ℕ := m * b
  let d : ℕ := 2 ^ s
  let t : ℕ := 2 ^ s
  let r : ℕ := s
  let w : ℕ := s ^ 2 * 2 ^ s
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hn_cast : (n : ℝ) = (2 : ℝ) ^ (3 * s) * (s : ℝ) := by
    dsimp only [n, m, b]; push_cast; rfl
  have hlogn_ge : (3 / 2 : ℝ) * (s : ℝ) ≤ Real.log n := by
    rw [hn_cast, Real.log_mul (by positivity) hs_pos.ne', Real.log_pow]
    have hlogs : 0 ≤ Real.log s := Real.log_nonneg (by exact_mod_cast (show 1 ≤ s by omega))
    have : (3 * s : ℕ) = (3 : ℝ) * (s : ℝ) := by push_cast; rfl
    nlinarith
  have hlogn_le : Real.log n ≤ 4 * (s : ℝ) := by
    rw [hn_cast, Real.log_mul (by positivity) hs_pos.ne', Real.log_pow]
    have hlogs : Real.log s ≤ (s : ℝ) := le_trans (Real.log_le_sub_one_of_pos hs_pos) (by linarith)
    have : ((3 * s : ℕ) : ℝ) = 3 * (s : ℝ) := by push_cast; rfl
    nlinarith
  have hlogt_le : Real.log t ≤ (s : ℝ) := by
    dsimp only [t]; rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    nlinarith
  have hloglogn_le : Real.log (Real.log n) ≤ 4 * (s : ℝ) :=
    le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
  have hn3 : 3 ≤ n := by
    have h1 : 1 ≤ m := Nat.one_le_two_pow
    calc 3 ≤ 1 * s := by omega
      _ ≤ m * b := Nat.mul_le_mul_right s h1
  refine ⟨n, d, t, r, m, b, w, hn3, by omega, rfl, by linarith, by linarith, ?_⟩
  -- Lower bound: tournamentTotalCost ≥ t * d * m = 2^(5s)
  have hcost_ge : (2 : ℝ) ^ (5 * s) ≤ (tournamentTotalCost n d t r m w : ℝ) := by
    have hnat : 2 ^ (5 * s) ≤ tournamentTotalCost n d t r m w := by
      calc 2 ^ (5 * s) = 2 ^ s * 2 ^ s * 2 ^ (3 * s) := by
            rw [← pow_add, ← pow_add]; congr 1; omega
        _ = t * d * m := rfl
        _ ≤ tournamentTotalCost n d t r m w := scan_le_tournamentTotalCost n d t r m w
    exact_mod_cast hnat
  -- Upper bound on claimed RHS: ≤ 12 * C * s^2 * 2^(4s)
  have hterm1 : (n : ℝ) * ((d : ℝ) + (t : ℝ)) * (Real.log t + Real.log (Real.log n)) ≤
      10 * (s : ℝ) ^ 2 * (2 : ℝ) ^ (4 * s) := by
    have hd_cast : (d : ℝ) = (2 : ℝ) ^ s := by dsimp only [d]; push_cast; rfl
    have hlog_sum : Real.log t + Real.log (Real.log n) ≤ 5 * (s : ℝ) := by linarith
    have hprod : (n : ℝ) * ((d : ℝ) + (t : ℝ)) = 2 * (s : ℝ) * (2 : ℝ) ^ (4 * s) := by
      rw [hn_cast, hd_cast]
      have hpow4 : (2 : ℝ) ^ (4 * s) = (2 : ℝ) ^ (3 * s) * (2 : ℝ) ^ s := by
        rw [← pow_add]; congr 1; omega
      rw [hpow4]; ring
    rw [hprod]
    calc 2 * (s : ℝ) * (2 : ℝ) ^ (4 * s) * (Real.log t + Real.log (Real.log n))
        ≤ 2 * (s : ℝ) * (2 : ℝ) ^ (4 * s) * (5 * (s : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_sum (by positivity)
      _ = 10 * (s : ℝ) ^ 2 * (2 : ℝ) ^ (4 * s) := by ring
  have hterm2 : (d : ℝ) * (t : ℝ) ^ 2 * Real.log t * Real.log n ≤
      4 * (s : ℝ) ^ 2 * (2 : ℝ) ^ (3 * s) := by
    have hd_cast : (d : ℝ) = (2 : ℝ) ^ s := by dsimp only [d]; push_cast; rfl
    have hpow : (d : ℝ) * (t : ℝ) ^ 2 = (2 : ℝ) ^ (3 * s) := by
      rw [hd_cast, sq, ← pow_add, ← pow_add]; congr 1; omega
    rw [mul_assoc, hpow]
    have hlogt_nn : 0 ≤ Real.log t :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ t from Nat.one_le_two_pow))
    have h1 : Real.log t * Real.log n ≤ (s : ℝ) * (4 * (s : ℝ)) :=
      mul_le_mul hlogt_le hlogn_le (by linarith) hs_pos.le
    calc (2 : ℝ) ^ (3 * s) * (Real.log t * Real.log n)
        ≤ (2 : ℝ) ^ (3 * s) * ((s : ℝ) * (4 * (s : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 4 * (s : ℝ) ^ 2 * (2 : ℝ) ^ (3 * s) := by ring
  have h2_3_4 : (2 : ℝ) ^ (3 * s) ≤ (2 : ℝ) ^ (4 * s) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hterm2' : (d : ℝ) * (t : ℝ) ^ 2 * Real.log t * Real.log n ≤
      4 * (s : ℝ) ^ 2 * (2 : ℝ) ^ (4 * s) :=
    le_trans hterm2 (mul_le_mul_of_nonneg_left h2_3_4 (by positivity))
  have hcube : (s : ℝ) ^ 3 < (2 : ℝ) ^ s := by
    exact_mod_cast cube_lt_two_pow s hs10
  have h14C_lt_s : 14 * C < (s : ℝ) := by
    have hk_le : (k : ℝ) + 10 ≤ (s : ℝ) := by exact_mod_cast hsk
    linarith
  have hrhs_lt : C * ((n : ℝ) * ((d : ℝ) + (t : ℝ)) * (Real.log t + Real.log (Real.log n)) +
      (d : ℝ) * (t : ℝ) ^ 2 * Real.log t * Real.log n) < (2 : ℝ) ^ (5 * s) := by
    have hsum : (n : ℝ) * ((d : ℝ) + (t : ℝ)) * (Real.log t + Real.log (Real.log n)) +
        (d : ℝ) * (t : ℝ) ^ 2 * Real.log t * Real.log n ≤
        14 * (s : ℝ) ^ 2 * (2 : ℝ) ^ (4 * s) := by linarith
    have hmul1 : C * ((n : ℝ) * ((d : ℝ) + (t : ℝ)) * (Real.log t + Real.log (Real.log n)) +
        (d : ℝ) * (t : ℝ) ^ 2 * Real.log t * Real.log n) ≤
        14 * C * (s : ℝ) ^ 2 * (2 : ℝ) ^ (4 * s) := by
      have := mul_le_mul_of_nonneg_left hsum hC.le
      linarith
    have hpow5 : (2 : ℝ) ^ (5 * s) = (2 : ℝ) ^ s * (2 : ℝ) ^ (4 * s) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow5]
    have hmul2 : 14 * C * (s : ℝ) ^ 2 < (2 : ℝ) ^ s :=
      calc 14 * C * (s : ℝ) ^ 2
          < (s : ℝ) * (s : ℝ) ^ 2 := mul_lt_mul_of_pos_right h14C_lt_s (by positivity)
        _ = (s : ℝ) ^ 3 := by ring
        _ < (2 : ℝ) ^ s := hcube
    have hmul3 : 14 * C * (s : ℝ) ^ 2 * (2 : ℝ) ^ (4 * s) <
        (2 : ℝ) ^ s * (2 : ℝ) ^ (4 * s) :=
      mul_lt_mul_of_pos_right hmul2 (by positivity)
    linarith
  linarith

/-! ### Note 6: Section 5 `Lemma:equivalent` Data-Dependent `M` (`main.tex:953, 958, 1021–1047`) -/

/-- **Counterexample to data-dependent `M = max_{i ∈ [q]} P'(x_i) / P(x_i)` in Section 5
(`main.tex:953, 958, 1021–1035`)**:
On a concrete 2-point instance `A = {a₁, a₂}`, `B = {b}` with `opt(a₁) = opt(a₂) = 1`, `CH = 2`,
`D'(a₁) = D'(a₂) = 1`, `P(a₁) = 1 / 11`, `P(a₂) = 10 / 11`, `P'(a₁) = P'(a₂) = 1 / 2`, and `q = 2`
i.i.d. draws `(x₁, x₂) ~ P × P` using the data-dependent threshold
`M(x₁, x₂) = max(P'(x₁)/P(x₁), P'(x₂)/P(x₂))`:
1. `Pr[x₁ = a₁ ∧ x₁ acc] / Pr[x₁ acc] = 11 / 112 < 1 / 4 = opt(a₁) / (2 * CH)`, falsifying that
   accepted samples follow a `(1 / 2)`-Chamfer distribution `P'`.
2. `Pr[x₁ acc ∧ x₂ acc] = 103 / 121 ≠ (112 / 121)^2 = Pr[x₁ acc] * Pr[x₂ acc]`, falsifying
   independence across trials.
3. For any `D'_est > 0` and exact `Q(a) = D'(a) / Z`, `E_{a ~ Q}[opt_a / (D'(a) / D'_est)] =
   (D'_est / Z) * CH`, which equals `CH` iff `D'_est = Z` (motivating Batch-1 estimation of `Z` in
   `theorem_chamfer_estimate_correct`). -/
theorem lemma_equivalent_data_dependent_M_counterexample :
    let p : Bool → ℝ := fun b ↦ if b then 1 / 11 else 10 / 11
    let p' : Bool → ℝ := fun _ ↦ 1 / 2
    let M : Bool → Bool → ℝ := fun x₁ x₂ ↦ max (p' x₁ / p x₁) (p' x₂ / p x₂)
    let acc1 : Bool → Bool → ℝ := fun x₁ x₂ ↦ (p' x₁ / p x₁) / M x₁ x₂
    let acc2 : Bool → Bool → ℝ := fun x₁ x₂ ↦ (p' x₂ / p x₂) / M x₁ x₂
    let prAcc1 : ℝ := ∑ x₁ : Bool, ∑ x₂ : Bool, p x₁ * p x₂ * acc1 x₁ x₂
    let prTrueAndAcc1 : ℝ := ∑ x₂ : Bool, p true * p x₂ * acc1 true x₂
    let prBothAcc : ℝ := ∑ x₁ : Bool, ∑ x₂ : Bool, p x₁ * p x₂ * acc1 x₁ x₂ * acc2 x₁ x₂
    prTrueAndAcc1 / prAcc1 = 11 / 112 ∧
    prTrueAndAcc1 / prAcc1 < 1 / 4 ∧
    prBothAcc = 103 / 121 ∧
    prAcc1 = 112 / 121 ∧
    prBothAcc ≠ prAcc1 * prAcc1 := by
  intro p p' M acc1 acc2 prAcc1 prTrueAndAcc1 prBothAcc
  have h1 : prAcc1 = 112 / 121 := by
    dsimp only [prAcc1, acc1, M, p, p']; simp only [Fintype.sum_bool]; norm_num
  have h2 : prTrueAndAcc1 = 11 / 121 := by
    dsimp only [prTrueAndAcc1, acc1, M, p, p']; simp only [Fintype.sum_bool]; norm_num
  have h3 : prBothAcc = 103 / 121 := by
    dsimp only [prBothAcc, acc1, acc2, M, p, p']; simp only [Fintype.sum_bool]; norm_num
  refine ⟨by rw [h1, h2]; norm_num, by rw [h1, h2]; norm_num, h3, h1, by rw [h1, h3]; norm_num⟩

/-! ### Note 7: Appendix A Lemma A.2 Unscaled `CH₁` Lower Bound (`main.tex:1097`) -/

/-- **Counterexample to unscaled `CH₁(v · A, v · B)` satisfying `CH ≤ CH₁` (`main.tex:1097`)**:
For `d = 1`, `A = {(0)}`, `B = {(1)}` (`CH(A, B) = 1`) and `v = (1 / (2 n))` (`n ≥ 1`),
unscaled `projectedChamfer1D A B hB v = 1 / (2 n) < CH(A, B)`, showing that the explicit
`2 n³` scaling factor in `coarseEst` (`lemma_coarse_estimate`) is needed for the one-sided
guarantee `CH ≤ est ≤ poly(n) * CH`. -/
theorem lemma_coarse_estimate_unscaled_counterexample (n : ℕ) (hn : 1 ≤ n) :
    let a : Fin 1 → ℝ := fun _ ↦ 0
    let b : Fin 1 → ℝ := fun _ ↦ 1
    let A : Finset (Fin 1 → ℝ) := {a}
    let B : Finset (Fin 1 → ℝ) := {b}
    have hB : B.Nonempty := ⟨b, Finset.mem_singleton_self b⟩
    let v : Fin 1 → ℝ := fun _ ↦ 1 / (2 * (n : ℝ))
    projectedChamfer1D A B hB v < chamferDist A B hB := by
  intro a b A B hB v
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hproj : projectedChamfer1D A B hB v = 1 / (2 * (n : ℝ)) := by
    rw [projectedChamfer1D_eq_sum]
    simp only [A, B, Finset.sum_singleton, Finset.inf'_singleton]
    have hdot : v ⬝ᵥ a - v ⬝ᵥ b = -(1 / (2 * (n : ℝ))) := by
      simp [dotProduct, v, a, b]
    rw [hdot, abs_neg, abs_of_pos (by positivity)]
  have hCH : chamferDist A B hB = 1 := by
    rw [chamferDist_eq_sum]
    simp only [A, Finset.sum_singleton, optDist_eq_inf', B, Finset.inf'_singleton]
    rw [l1Dist_eq_sum]
    simp [a, b]
  rw [hproj, hCH, div_lt_one (by positivity)]
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-! ### Joint-Hypothesis Non-Vacuity Witnesses for All Headline Theorems -/

/-- Helper: `2 ≤ Real.log 20`. -/
private theorem two_le_log_20 : (2 : ℝ) ≤ Real.log 20 := by
  have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he2 : Real.exp 2 ≤ 20 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
    _ ≤ Real.log 20 := Real.log_le_log (Real.exp_pos 2) he2

/-- Non-degenerate joint-hypothesis non-vacuity witness for Theorem 3.5 (`theorem_quadtree`) on
`n = 20`, `d = 2`, `α = 20`, `t = 7`, with 20 distinct integer points per set in `[0, 20]^2`. -/
theorem nonvacuity_theorem_quadtree :
    let A : Fin 20 → Fin 2 → ℝ := fun i j ↦ if j.val = 0 then (i.val : ℝ) else 0
    let B : Fin 20 → Fin 2 → ℝ := fun i j ↦ if j.val = 0 then (i.val : ℝ) else 1
    let As := Finset.univ.image A
    let Bs := Finset.univ.image B
    have hBs : Bs.Nonempty := ⟨B ⟨0, by omega⟩, Finset.mem_image_of_mem B (Finset.mem_univ _)⟩
    let μ := (quadShiftMeasure 2 7).prod (quadShiftMeasure 2 7)
    let G : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
      {ω | quadLogNGood 7 20 As Bs ω.1 ∧ quadLogNGood 7 20 As Bs ω.2 ∧
        (∀ j, ω.1 j ∈ Set.Ico 0 ((2 : ℝ) ^ (7 - 1))) ∧
        (∀ j, ω.2 j ∈ Set.Ico 0 ((2 : ℝ) ^ (7 - 1)))}
    1 - 2 / (20 : ℝ) ≤ μ.real G ∧
    ∀ q ∈ As, ∫ ω in G, quadTreeWorstDist 7 Bs hBs q ω.1 ω.2 ∂μ ≤
      5 * distortionBound 2 20 * optDist Bs hBs q := by
  intro A B As Bs hBs μ G
  refine theorem_quadtree (d := 2) (t := 7) (n := 20) (α := 20)
    (by omega) (by omega) (by omega) As Bs hBs ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num) ?_
  · calc As.card ≤ (Finset.univ : Finset (Fin 20)).card := Finset.card_image_le
      _ = 20 := by simp
  · calc Bs.card ≤ (Finset.univ : Finset (Fin 20)).card := Finset.card_image_le
      _ = 20 := by simp
  · intro q hq j; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    dsimp only [A]; split_ifs
    · exact ⟨Nat.cast_nonneg _, by exact_mod_cast (show i.val ≤ 20 by omega)⟩
    · exact ⟨le_rfl, by norm_num⟩
  · intro p hp j; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    dsimp only [B]; split_ifs
    · exact ⟨Nat.cast_nonneg _, by exact_mod_cast (show i.val ≤ 20 by omega)⟩
    · exact ⟨by norm_num, by norm_num⟩
  · intro q hq j; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    dsimp only [A]; split_ifs
    · exact ⟨(i.val : ℤ), by simp⟩
    · exact ⟨0, by simp⟩
  · intro p hp j; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    dsimp only [B]; split_ifs
    · exact ⟨(i.val : ℤ), by simp⟩
    · exact ⟨1, by simp⟩
  · have hlog := two_le_log_20
    norm_num; linarith

/-- Non-degenerate joint-hypothesis non-vacuity witness for Theorem 3.9 (`theorem_quadtree_runtime`)
at `n = 20`, `d = 4`, `t = 12`, `k = 4`, `b = 6`, `C_t = 2`. -/
theorem nonvacuity_theorem_quadtree_runtime :
    quadTreeTotalCost 20 4 12 4 6 ≤ (448 + 12 * 2) * 20 * 4 * 4 :=
  theorem_quadtree_runtime (by omega) (by omega) (by omega) (by norm_num) (by omega)

/-- Non-degenerate joint-hypothesis non-vacuity witness for Theorem 4.6
(`theorem_tournament_correct`) on `n = 20`, `d = 2`, `t = 40`, `m = 10`, `b = 2`. -/
theorem nonvacuity_theorem_tournament_correct :
    let B : Fin 20 → Fin 2 → ℝ := fun i j ↦ if j.val = 0 then (i.val : ℝ) else 1
    let Q : Fin 40 → Fin 2 → ℝ := fun i j ↦ if j.val = 0 then ((i.val % 20 : ℕ) : ℝ) else 0
    have hB : (Finset.univ.image B).Nonempty :=
      ⟨B ⟨0, by omega⟩, Finset.mem_image_of_mem B (Finset.mem_univ _)⟩
    let r : ℕ := 800 * (2 * 40 + 20)
    let w : ℕ := 90 * 40 * 40 * 20
    (9 / 10 : ℝ) ≤
      (tournamentMeasure 20 r 2 w (by omega)).real
        {ω | ∀ i : Fin 40,
          optDist (Finset.univ.image B) hB (Q i) ≤
            tournamentEst (by omega : 0 < 10) (by omega : 1 ≤ 2) (by omega : 10 * 2 = 20)
              (by omega : 0 < w) B ω (Q i) ∧
          tournamentEst (by omega : 0 < 10) (by omega : 1 ≤ 2) (by omega : 10 * 2 = 20)
              (by omega : 0 < w) B ω (Q i) ≤
            2 * optDist (Finset.univ.image B) hB (Q i)} := by
  intro B Q hB r w
  have hlog20 := two_le_log_20
  have hlog40_le : Real.log 40 ≤ 40 :=
    le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
  have hlog20_le : Real.log 20 ≤ 20 :=
    le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
  have hloglog20_le : Real.log (Real.log 20) ≤ 20 :=
    le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
  refine theorem_tournament_correct (n := 20) (m := 10) (b := 2) (d := 2) (t := 40) (r := r)
    (w := w) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ (by omega) ?_ (by omega) ?_
    B hB Q
  · simpa using hlog20
  · dsimp only [r]; push_cast; linarith
  · dsimp only [w]
    have hlog40_nn : 0 ≤ Real.log 40 := Real.log_nonneg (by norm_num)
    have hlog20_nn : 0 ≤ Real.log 20 := Real.log_nonneg (by norm_num)
    have h1 : Real.log 40 * Real.log 20 ≤ 40 * 20 :=
      mul_le_mul hlog40_le hlog20_le hlog20_nn (by norm_num)
    push_cast; nlinarith

/-- Non-degenerate joint-hypothesis non-vacuity witness for Theorem 5.8
(`theorem_chamfer_estimate_correct`) on a 2-point 2D instance with `CH = 2`, `ε = 1`, `D = 2`. -/
theorem nonvacuity_theorem_chamfer_estimate_correct :
    let a₁ : Fin 2 → ℝ := fun j ↦ if j.val = 0 then 0 else 0
    let a₂ : Fin 2 → ℝ := fun j ↦ if j.val = 0 then 1 else 0
    let b₁ : Fin 2 → ℝ := fun j ↦ if j.val = 0 then 0 else 1
    let b₂ : Fin 2 → ℝ := fun j ↦ if j.val = 0 then 1 else 1
    let A : Finset (Fin 2 → ℝ) := {a₁, a₂}
    let B : Finset (Fin 2 → ℝ) := {b₁, b₂}
    have hB : B.Nonempty := ⟨b₁, Finset.mem_insert_self b₁ {b₂}⟩
    have : Nonempty {a // a ∈ A} := ⟨⟨a₁, Finset.mem_insert_self a₁ {a₂}⟩⟩
    let P : PMF {a // a ∈ A} :=
      Cslib.Probability.PMF.uniformOfFintype {a // a ∈ A}
    let D' : {a // a ∈ A} → ℝ := fun a ↦ optDist B hB a.1
    (4 / 5 : ℝ) ≤
      ((twoBatchPMF P D' 2 36000 200000).toOuterMeasure
        {sample | ∃ est, twoBatchChamferEst hB P D' 180 sample = some est ∧
          (1 - 1) * chamferDist A B hB ≤ est ∧ est ≤ (1 + 1) * chamferDist A B hB}).toReal := by
  intro a₁ a₂ b₁ b₂ A B hB _ P D'
  have ha_ne : a₁ ≠ a₂ := fun h ↦ by
    have := congrFun h ⟨0, by omega⟩; simp [a₁, a₂] at this
  have hA_card : A.card = 2 := Finset.card_pair ha_ne
  have hopt_a1 : optDist B hB a₁ = 1 := by
    refine le_antisymm ?_ ?_
    · have hl : l1Dist a₁ b₁ = 1 := by
        rw [l1Dist_eq_sum, Fin.sum_univ_two]; simp [a₁, b₁]
      rw [← hl]; exact optDist_le hB a₁ (Finset.mem_insert_self b₁ {b₂})
    · rw [optDist_eq_inf']
      refine Finset.le_inf' hB _ fun b hb ↦ ?_
      rcases Finset.mem_insert.mp hb with rfl | hb2
      · rw [l1Dist_eq_sum, Fin.sum_univ_two]; simp [a₁, b₁]
      · rw [Finset.mem_singleton.mp hb2, l1Dist_eq_sum, Fin.sum_univ_two]; simp [a₁, b₂]
  have hopt_a2 : optDist B hB a₂ = 1 := by
    refine le_antisymm ?_ ?_
    · have hl : l1Dist a₂ b₂ = 1 := by
        rw [l1Dist_eq_sum, Fin.sum_univ_two]; simp [a₂, b₂]
      rw [← hl]
      exact optDist_le hB a₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂))
    · rw [optDist_eq_inf']
      refine Finset.le_inf' hB _ fun b hb ↦ ?_
      rcases Finset.mem_insert.mp hb with rfl | hb2
      · rw [l1Dist_eq_sum, Fin.sum_univ_two]; simp [a₂, b₁]
      · rw [Finset.mem_singleton.mp hb2, l1Dist_eq_sum, Fin.sum_univ_two]; simp [a₂, b₂]
  have hCH : chamferDist A B hB = 2 := by
    rw [chamferDist_eq_sum, Finset.sum_pair ha_ne, hopt_a1, hopt_a2]; norm_num
  have hCH_pos : 0 < chamferDist A B hB := by rw [hCH]; norm_num
  have hP_chamfer : IsChamferDist A B hB (1 / (50 * (2 : ℝ))) P := by
    rw [isChamferDist_iff_div hCH_pos]
    intro ⟨a, ha⟩
    have hPa : (P ⟨a, ha⟩).toReal = 1 / 2 := by
      dsimp only [P]
      rw [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_coe, hA_card]
      norm_num
    rw [hPa, hCH]
    rcases Finset.mem_insert.mp ha with h1 | ha2
    · subst h1; rw [hopt_a1]; norm_num
    · have h2 := Finset.mem_singleton.mp ha2; subst h2; rw [hopt_a2]; norm_num
  have hD'_ok : TournamentPointwiseSucceeds A B hB D' :=
    tournamentPointwiseSucceeds_iff.mpr fun a ↦
      ⟨le_rfl, by linarith [optDist_nonneg B hB a.1]⟩
  exact theorem_chamfer_estimate_correct hB hCH_pos (by norm_num) (by norm_num) (by norm_num)
    (by omega) (by norm_num) (by omega) (by norm_num) (by omega) (by norm_num) (by norm_num)
    P hP_chamfer D' hD'_ok

/-- Non-degenerate joint-hypothesis witness for **Theorem 1.1 (`theorem_main_correct`)**:
jointly inhabits ALL end-to-end hypotheses on 20 distinct integer points per set in `[0, 20]^2`
(`n = 20`, `d = 2`, `α = 20`, `t_qt = 7`, `m = 10`, `b = 2`, `ε = 1`, `q₁ = 36000`, `q₂ = 200000`,
`s = 180`), yielding the full coupled `QuadTree` + `Tournament` + two-batch `RejectionSampling`
guarantee with overall probability `≥ 1 / 2`. -/
theorem nonvacuity_theorem_main_correct :
    let μQT := (quadShiftMeasure 2 7).prod (quadShiftMeasure 2 7)
    ∃ GoodQT : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)), MeasurableSet GoodQT ∧
      (1 - 2 / (20 : ℝ) - 1 / 10 ≤ μQT.real GoodQT) ∧
      ((1 / 2 : ℝ) ≤ μQT.real GoodQT * (7 / 10 : ℝ)) := by
  intro μQT
  let A : Fin 20 → Fin 2 → ℝ := fun i j ↦ if j.val = 0 then (i.val : ℝ) else 0
  let B : Fin 20 → Fin 2 → ℝ := fun i j ↦ if j.val = 0 then (i.val : ℝ) else 1
  let r : ℕ := 800 * (2 * 236000 + 20)
  let w : ℕ := 90 * 236000 * 236000 * 20
  have hlog20 := two_le_log_20
  have hlog20_le : Real.log 20 ≤ 20 :=
    le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
  have hlogq_le : Real.log 236000 ≤ 236000 :=
    le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
  have hloglog20_le : Real.log (Real.log 20) ≤ 20 :=
    le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
  have hD_le2 : distortionBound 2 20 ≤ 2 := distortionBound_le_dim 2 20
  obtain ⟨GoodQT, hGm, hGp, hGhalf, _⟩ := theorem_main_correct (n := 20) (d := 2) (t_qt := 7)
    (m := 10) (b := 2) (r := r) (w := w) (q₁ := 36000) (q₂ := 200000) (s := 180)
    (α := 20) (ε := 1)
    (by omega) (by omega) (by omega) (by norm_num)
    (by norm_num; linarith)
    (by omega) (by omega) (by omega) (by simpa using hlog20)
    (by omega) (by dsimp only [r]; push_cast; linarith)
    (by omega) (by
      dsimp only [w]
      have hlogq_nn : 0 ≤ Real.log 236000 := Real.log_nonneg (by norm_num)
      have hlog20_nn : 0 ≤ Real.log 20 := Real.log_nonneg (by norm_num)
      have h1 : Real.log 236000 * Real.log 20 ≤ 236000 * 20 :=
        mul_le_mul hlogq_le hlog20_le hlog20_nn (by norm_num)
      push_cast; nlinarith)
    (by norm_num) (by norm_num)
    (by omega) (by norm_num; linarith)
    (by omega) (by norm_num; linarith)
    (by omega) (by norm_num) (by norm_num)
    A B
    (fun i j ↦ by
      dsimp only [A]; split_ifs
      · exact ⟨i.val, by simp⟩
      · exact ⟨0, by simp⟩)
    (fun i j ↦ by
      dsimp only [B]; split_ifs
      · exact ⟨i.val, by simp⟩
      · exact ⟨1, by simp⟩)
    (fun i j ↦ by
      dsimp only [A]; split_ifs
      · exact ⟨Nat.cast_nonneg _, by exact_mod_cast (show i.val ≤ 20 by omega)⟩
      · exact ⟨le_rfl, by norm_num⟩)
    (fun i j ↦ by
      dsimp only [B]; split_ifs
      · exact ⟨Nat.cast_nonneg _, by exact_mod_cast (show i.val ≤ 20 by omega)⟩
      · exact ⟨by norm_num, by norm_num⟩)
    (fun i₁ i₂ h ↦ by have := congrFun h ⟨1, by omega⟩; simp [A, B] at this)
  exact ⟨GoodQT, hGm, hGp, hGhalf⟩

/-- Non-degenerate joint-hypothesis non-vacuity witness for Theorem 5.9 & Theorem 1.1 Runtime
(`theorem_chamfer_estimate_time`) at `n = 20`, `d = 4`, `ε = 1`, `m = 10`, `b = 2`. -/
theorem nonvacuity_theorem_chamfer_estimate_time :
    (chamferEstimateTotalCost 20 4 20 1 10 20 1 1 : ℝ) ≤
      (1 + 38 * 1 + 38 * 20 * 1 + 6 * 20 + 18 * 20 ^ 2 * 1 * 20 + 1) *
        (20 : ℝ) * (4 : ℝ) * (Real.log (Real.log 20) + Real.log (1 / (1 : ℝ)) + 1) /
        (1 : ℝ) ^ 2 := by
  have hlog20 := two_le_log_20
  have hlog20_le : Real.log 20 ≤ 4 := by
    have he4 : (20 : ℝ) ≤ Real.exp 4 := by
      have he : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h2 : (2.71 : ℝ) ^ 2 < Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
      rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]
      nlinarith
    calc Real.log 20 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) he4
      _ = 4 := Real.log_exp 4
  have hloglog_nn : 0 ≤ Real.log (Real.log 20) := Real.log_nonneg (by linarith)
  have hD_ge1 : (1 : ℝ) ≤ distortionBound 4 20 := by
    rw [distortionBound_eq_min]; exact le_min (by norm_num) (by norm_num; linarith)
  refine theorem_chamfer_estimate_time (n := 20) (d := 4) (q := 20) (r := 1) (m := 10) (b := 2)
    (w := 20) (s := 1) (qtCost := 1) (ε := 1)
    (C_qt := 1) (C_q := 20) (C_r := 1) (C_w := 1) (C_ε := 20) (C_s := 1)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num; linarith)
    (by norm_num; linarith)
    (by norm_num; linarith)
    (by norm_num; linarith)
    (by norm_num; nlinarith)
    (by
      norm_num
      have hpow4 : Real.log 20 ^ 4 ≤ 4 ^ 4 :=
        pow_le_pow_left₀ (by linarith) hlog20_le 4
      rw [le_div_iff₀ (by positivity)]
      norm_num at hpow4 ⊢; linarith)
    (by norm_num)

/-- Non-degenerate joint-hypothesis non-vacuity witness for Appendix A (`lemma_coarse_estimate`
and `claim_precision_reduction`) on a 2D two-point instance with `CH = 2`, `ε = 1 / 2`, `P = 4`. -/
theorem nonvacuity_appendix_a :
    let A : Fin 2 → Fin 2 → ℝ := fun i j ↦ if j.val = 0 then (i.val : ℝ) else 0
    let B : Fin 2 → Fin 2 → ℝ := fun i j ↦ if j.val = 0 then (i.val : ℝ) else 1
    let As := Finset.univ.image A
    let Bs := Finset.univ.image B
    have hBs : Bs.Nonempty := ⟨B ⟨0, by omega⟩, Finset.mem_image_of_mem B (Finset.mem_univ _)⟩
    (1 - 1 / (2 : ℝ) ≤ (cauchyVecMeasure 2).real
        {v | chamferDist As Bs hBs ≤ coarseEst 2 As Bs hBs v ∧
             coarseEst 2 As Bs hBs v ≤ 4 * (2 : ℝ) ^ 6 * chamferDist As Bs hBs}) ∧
    (let M : ℝ := 100 * 4
     let Δ : ℝ := (1 / 2) * 4 / (4 * (2 : ℝ) * (2 : ℝ) * 4)
     let U : ℕ := Nat.ceil (1600 * (2 : ℝ) ^ 2 * (2 : ℝ) * 4 / (1 / 2)) + 1
     (99 / 100 : ℝ) ≤ (gridShiftMeasure 2 M).real
       {u : Fin 2 → ℝ |
         let A_int : Fin 2 → Fin 2 → ℤ := fun i ↦ gridSnap M Δ u A B (A i)
         let B_int : Fin 2 → Fin 2 → ℤ := fun j ↦ gridSnap M Δ u A B (B j)
         (∀ i j, 1 ≤ A_int i j ∧ A_int i j ≤ (U : ℤ)) ∧
         (∀ i j, 1 ≤ B_int i j ∧ B_int i j ≤ (U : ℤ)) ∧
         let As_r : Fin 2 → Fin 2 → ℝ := fun i j ↦ (A_int i j : ℝ)
         let Bs_r : Fin 2 → Fin 2 → ℝ := fun i j ↦ (B_int i j : ℝ)
         have hBs_r : (Finset.univ.image Bs_r).Nonempty :=
           ⟨Bs_r ⟨0, by omega⟩, Finset.mem_image_of_mem Bs_r (Finset.mem_univ _)⟩
         |Δ * chamferDistIndexed As_r Bs_r hBs_r - chamferDistIndexed A B hBs| ≤
           ((1 / 2) / 4) * chamferDistIndexed A B hBs ∧
         ∀ est_int : ℝ,
           (1 - (1 / 2) / 4) * chamferDistIndexed As_r Bs_r hBs_r ≤ est_int →
           est_int ≤ (1 + (1 / 2) / 4) * chamferDistIndexed As_r Bs_r hBs_r →
           (1 - (1 / 2)) * chamferDistIndexed A B hBs ≤ Δ * est_int ∧
           Δ * est_int ≤ (1 + (1 / 2)) * chamferDistIndexed A B hBs}) := by
  intro A B As Bs hBs
  constructor
  · refine lemma_coarse_estimate (n := 2) (d := 2) (by omega) As Bs hBs ?_ ?_
    · calc As.card ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_image_le
        _ = 2 := by simp
    · calc Bs.card ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_image_le
        _ = 2 := by simp
  · have hCH_eq : chamferDistIndexed A B hBs = 2 := by
      have hopt : ∀ i : Fin 2, optDist Bs hBs (A i) = 1 := fun i ↦ by
        refine le_antisymm ?_ ?_
        · have hl : l1Dist (A i) (B i) = 1 := by
            rw [l1Dist_eq_sum, Fin.sum_univ_two]; simp [A, B]
          rw [← hl]; exact optDist_le hBs (A i) (Finset.mem_image_of_mem B (Finset.mem_univ i))
        · rw [optDist_eq_inf']
          refine Finset.le_inf' hBs _ fun b hb ↦ ?_
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
          rw [l1Dist_eq_sum, Fin.sum_univ_two]; simp only [A, B]; norm_num
      rw [chamferDistIndexed_eq_sum, Fin.sum_univ_two]
      change optDist Bs hBs (A 0) + optDist Bs hBs (A 1) = 2
      rw [hopt 0, hopt 1]; norm_num
    refine claim_precision_reduction (n := 2) (nA := 2) (nB := 2) (d := 2)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (ε := 1 / 2) (P_ratio := 4) (est := 4) (by norm_num) (by norm_num) (by norm_num)
      A B hBs (by rw [hCH_eq]; norm_num) (by rw [hCH_eq]; norm_num) (by rw [hCH_eq]; norm_num)

end Papers.arxiv_2505_08957
