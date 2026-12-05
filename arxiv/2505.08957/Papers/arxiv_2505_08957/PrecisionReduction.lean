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

public import CslibFrontier.Probability.LocalitySensitiveHash.PStable
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2505_08957.Defs
public import Papers.arxiv_2505_08957.TournamentCauchy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix A: Reducing the Bit Precision of Inputs

Formalization of Appendix A (L1074–1100) of Ying Feng and Piotr Indyk,
*Even Faster Algorithm for the Chamfer Distance* (`arXiv:2505.08957`):
- **Lemma A.2 (`lemma_coarse_estimate`, `oneDimNearestNeighbor_at_adjacent`, `coarseEst_time`)**:
  A single Cauchy projection `v ~ Cauchy(0, 1)^d` preserves all `n²` pairwise distances within a
  factor `2 n³` with probability `≥ 1 - 1 / n`, so `est := 2 n³ * CH₁(v · A, v · B)` satisfies
  `CH(A, B) ≤ est ≤ 4 n⁶ * CH(A, B)` with probability `≥ 1 - 1 / n`. Moreover, 1D nearest
  neighbors in a sorted array are attained at adjacent elements, giving total runtime
  `O(n d + n log log n)`.
- **Claim A.1 / Lemma A.3 of `[BIJ24]` (`claim_precision_reduction`)**:
  Proved unconditionally under standard Lean axioms! Given a coarse `P_ratio`-approximation `est`
  (`CH ≤ est ≤ P_ratio * CH`), a random shifted `M`-grid (`M = 100 * est`) isolates every point of
  `A` with its nearest neighbor in `B` with probability `≥ 99 / 100`; relocating occupied cells
  to separated slots and snapping to step `Δ = ε * est / (4 n d P_ratio)` maps all points to
  `{1, ..., U}^d` (`U ≤ 1600 n² d P_ratio / ε + 2`) while preserving Chamfer distance up to
  `(1 ± ε / 4)`, so any `(1 ± ε / 4)`-approximation on the bounded integer instance yields a
  `(1 ± ε)`-approximation to the original Chamfer distance.

## Main definitions

* `Papers.arxiv_2505_08957.projectedChamfer1D`, `coarseEst`, `coarseEstTotalCost`: 1D Cauchy
  projection coarse estimator and operation count.
* `Papers.arxiv_2505_08957.gridShiftMeasure`, `chamferDistIndexed`, `gridOccupiedCells`,
  `gridCellIdx`, `gridRelocate`, `gridSnap`: random shifted grid and integer precision reduction.

## Main results

* `Papers.arxiv_2505_08957.oneDimNearestNeighbor_at_adjacent`: 1D sorted adjacent-neighbor
  exactness (L1098–1099).
* `Papers.arxiv_2505_08957.lemma_coarse_estimate`, `coarseEst_time` (Lemma A.2, L1090–1100).
* `Papers.arxiv_2505_08957.claim_precision_reduction` (Claim A.1 / Lemma A.3 of `[BIJ24]`,
  L1082–1086).
-/

public section

namespace Papers.arxiv_2505_08957

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal BigOperators

/-! ### Lemma A.2: 1D Sorted Nearest Neighbors and Cauchy Coarse Estimator -/

/-- Exact 1D nearest-neighbor distance from `x` to a sorted array `b : Fin m → ℝ` (`m ≥ 1`)
is attained either at an endpoint (`b 0` or `b (m - 1)`) or at an adjacent pair bracketing `x`
(Appendix A, L1098–1099). -/
theorem oneDimNearestNeighbor_at_adjacent {m : ℕ} (hm : 1 ≤ m) {b : Fin m → ℝ}
    (hmono : Monotone b) (x : ℝ) :
    let hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    let dMin := Finset.univ.inf' hne (fun j : Fin m ↦ |x - b j|)
    (x ≤ b ⟨0, hm⟩ → dMin = |x - b ⟨0, hm⟩|) ∧
    (b ⟨m - 1, by omega⟩ ≤ x → dMin = |x - b ⟨m - 1, by omega⟩|) ∧
    (b ⟨0, hm⟩ ≤ x → x ≤ b ⟨m - 1, by omega⟩ → 2 ≤ m →
      ∃ (k : Fin m) (hk : k.val + 1 < m),
        b k ≤ x ∧ x ≤ b ⟨k.val + 1, hk⟩ ∧
        dMin = min |x - b k| |x - b ⟨k.val + 1, hk⟩|) := by
  intro hne dMin
  refine ⟨fun hle0 ↦ ?_, fun hgeLast ↦ ?_, fun hge0 hleLast hm2 ↦ ?_⟩
  · refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ _))
      (Finset.le_inf' hne _ fun j _ ↦ ?_)
    have hbj : b ⟨0, hm⟩ ≤ b j := hmono (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ _))
      (Finset.le_inf' hne _ fun j _ ↦ ?_)
    have hbj : b j ≤ b ⟨m - 1, by omega⟩ := hmono (Fin.le_iff_val_le_val.mpr (by dsimp only; omega))
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · -- m ≥ 2: take k = max {j | b j ≤ x}; if k = m - 1 then x = b (m - 1), shift to m - 2
    let S := Finset.univ.filter fun j : Fin m ↦ b j ≤ x
    have hS_ne : S.Nonempty := ⟨⟨0, hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge0⟩⟩
    let kMax := S.max' hS_ne
    have hkMax_le : b kMax ≤ x := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
    by_cases hlast : kMax.val + 1 < m
    · have hk1_gt : x < b ⟨kMax.val + 1, hlast⟩ := by
        by_contra hle; push Not at hle
        have hmem : (⟨kMax.val + 1, hlast⟩ : Fin m) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
        have hle_max := Finset.le_max' S _ hmem
        have : kMax.val + 1 ≤ kMax.val := Fin.le_iff_val_le_val.mp hle_max
        omega
      refine ⟨kMax, hlast, hkMax_le, le_of_lt hk1_gt, ?_⟩
      refine le_antisymm
        (le_min (Finset.inf'_le (f := fun j : Fin m ↦ |x - b j|) (Finset.mem_univ kMax))
          (Finset.inf'_le (f := fun j : Fin m ↦ |x - b j|)
            (Finset.mem_univ (⟨kMax.val + 1, hlast⟩ : Fin m))))
        (Finset.le_inf' hne _ fun j _ ↦ ?_)
      by_cases hj : j.val ≤ kMax.val
      · have hbj : b j ≤ b kMax := hmono (Fin.le_iff_val_le_val.mpr hj)
        have h1 : |x - b kMax| ≤ |x - b j| := by
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        exact le_trans (min_le_left _ _) h1
      · have hj1 : kMax.val + 1 ≤ j.val := by omega
        have hbj : b ⟨kMax.val + 1, hlast⟩ ≤ b j := hmono (Fin.le_iff_val_le_val.mpr hj1)
        have h1 : |x - b ⟨kMax.val + 1, hlast⟩| ≤ |x - b j| := by
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        exact le_trans (min_le_right _ _) h1
    · have hk_eq : kMax = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hx_eq : x = b ⟨m - 1, by omega⟩ := le_antisymm hleLast (hk_eq ▸ hkMax_le)
      have heq : (⟨m - 2 + 1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      refine ⟨⟨m - 2, by omega⟩, by dsimp only; omega, ?_, ?_, ?_⟩
      · exact le_trans (hmono (Fin.le_iff_val_le_val.mpr (by dsimp only; omega)))
          (le_of_eq hx_eq.symm)
      · rw [heq]; exact hleLast
      · have h0 : |x - b ⟨m - 1, by omega⟩| = 0 := abs_eq_zero.mpr (sub_eq_zero.mpr hx_eq)
        rw [heq, h0]
        refine le_antisymm ?_ (Finset.le_inf' hne _ fun j _ ↦ le_trans (min_le_right _ _)
          (abs_nonneg _))
        calc dMin ≤ |x - b ⟨m - 1, by omega⟩| :=
              Finset.inf'_le (f := fun j : Fin m ↦ |x - b j|) (Finset.mem_univ ⟨m - 1, by omega⟩)
          _ = 0 := h0
          _ = min |x - b ⟨m - 2, by omega⟩| 0 := (min_eq_right (abs_nonneg _)).symm

/-- Elementary bound `Real.arctan u ≤ u` for all `0 ≤ u`. -/
private theorem arctan_le_self {u : ℝ} (hu : 0 ≤ u) : Real.arctan u ≤ u := by
  have hcont : Continuous (fun x : ℝ ↦ (1 : ℝ) / (1 + x ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_pow 2)) (fun x ↦ by positivity)
  have hdiff : Real.arctan u = ∫ x in (0 : ℝ)..u, (1 : ℝ) / (1 + x ^ 2) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ Real.hasDerivAt_arctan x) (hcont.intervalIntegrable 0 u)
    rw [Real.arctan_zero, sub_zero] at h
    exact h.symm
  have hconst : ∫ _ in (0 : ℝ)..u, (1 : ℝ) = u := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  calc Real.arctan u
      = ∫ x in (0 : ℝ)..u, (1 : ℝ) / (1 + x ^ 2) := hdiff
    _ ≤ ∫ _ in (0 : ℝ)..u, (1 : ℝ) := by
      refine intervalIntegral.integral_mono_on hu (hcont.intervalIntegrable (μ := volume) 0 u)
        (continuous_const.intervalIntegrable (μ := volume) 0 u) fun x _ ↦ ?_
      rw [div_le_one (by positivity)]
      nlinarith [sq_nonneg x]
    _ = u := hconst

/-- Two-sided Cauchy tail bound for `T > 0`:
`Pr[|Z| < 1/T ∨ T < |Z|] ≤ 4 / (π * T)` for `Z ~ Cauchy(0, 1)`. -/
private theorem cauchyMeasure_two_sided_tail_le {T : ℝ} (hT : 0 < T) :
    (ProbabilityTheory.cauchyMeasure 0 1).real {z : ℝ | |z| < 1 / T ∨ T < |z|} ≤
      4 / (Real.pi * T) := by
  have hlo : (ProbabilityTheory.cauchyMeasure 0 1).real {z : ℝ | |z| < 1 / T} ≤
      2 / (Real.pi * T) := by
    have hmono : (ProbabilityTheory.cauchyMeasure 0 1).real {z : ℝ | |z| < 1 / T} ≤
        (ProbabilityTheory.cauchyMeasure 0 1).real {z : ℝ | |z| ≤ 1 / T} :=
      measureReal_mono (fun z (hz : |z| < 1 / T) ↦ le_of_lt hz)
    rw [cauchyMeasure_abs_le_eq_arctan (by positivity)] at hmono
    have ha := arctan_le_self (show 0 ≤ 1 / T by positivity)
    have hmul : (2 / Real.pi) * Real.arctan (1 / T) ≤ (2 / Real.pi) * (1 / T) :=
      mul_le_mul_of_nonneg_left ha (by positivity)
    calc (ProbabilityTheory.cauchyMeasure 0 1).real {z : ℝ | |z| < 1 / T}
        ≤ (2 / Real.pi) * Real.arctan (1 / T) := hmono
      _ ≤ (2 / Real.pi) * (1 / T) := hmul
      _ = 2 / (Real.pi * T) := by ring
  have hhi : (ProbabilityTheory.cauchyMeasure 0 1).real {z : ℝ | T < |z|} ≤
      2 / (Real.pi * T) := by
    have hcompl : {z : ℝ | T < |z|} = ({z : ℝ | |z| ≤ T})ᶜ := by ext z; simp [not_le]
    have hm : MeasurableSet {z : ℝ | |z| ≤ T} :=
      measurableSet_le continuous_abs.measurable measurable_const
    rw [hcompl, probReal_compl_eq_one_sub hm, cauchyMeasure_abs_le_eq_arctan hT.le]
    have hinv := Real.arctan_inv_of_pos hT
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hrew : 1 - 2 / Real.pi * Real.arctan T = (2 / Real.pi) * Real.arctan T⁻¹ := by
      rw [hinv, mul_sub, show (2 / Real.pi) * (Real.pi / 2) = 1 by field_simp]
    rw [hrew]
    have ha := arctan_le_self (inv_nonneg.mpr hT.le)
    have hmul : (2 / Real.pi) * Real.arctan T⁻¹ ≤ (2 / Real.pi) * T⁻¹ :=
      mul_le_mul_of_nonneg_left ha (by positivity)
    calc (2 / Real.pi) * Real.arctan T⁻¹
        ≤ (2 / Real.pi) * T⁻¹ := hmul
      _ = 2 / (Real.pi * T) := by rw [inv_eq_one_div, div_mul_div_comm, mul_one]
  have hunion : {z : ℝ | |z| < 1 / T ∨ T < |z|} =
      {z : ℝ | |z| < 1 / T} ∪ {z : ℝ | T < |z|} := rfl
  rw [hunion]
  have hsub := measureReal_union_le (μ := ProbabilityTheory.cauchyMeasure 0 1)
    {z : ℝ | |z| < 1 / T} {z : ℝ | T < |z|}
  have hadd : 2 / (Real.pi * T) + 2 / (Real.pi * T) = 4 / (Real.pi * T) := by ring
  linarith

/-- One-dimensional projected Chamfer distance `CH₁(v · A, v · B)` for a single projection
vector `v : Fin d → ℝ` (Appendix A, L1097). -/
def projectedChamfer1D {d : ℕ} (A B : Finset (Fin d → ℝ)) (hB : B.Nonempty)
    (v : Fin d → ℝ) : ℝ :=
  ∑ a ∈ A, B.inf' hB (fun b ↦ |v ⬝ᵥ a - v ⬝ᵥ b|)

/-- Explicit sum formula for `projectedChamfer1D`. -/
theorem projectedChamfer1D_eq_sum {d : ℕ} (A B : Finset (Fin d → ℝ)) (hB : B.Nonempty)
    (v : Fin d → ℝ) :
    projectedChamfer1D A B hB v = ∑ a ∈ A, B.inf' hB (fun b ↦ |v ⬝ᵥ a - v ⬝ᵥ b|) := by rfl

/-- Rescaled coarse Chamfer estimate `est(v) = 2 n³ * CH₁(v · A, v · B)` satisfying
`CH(A, B) ≤ est(v) ≤ 4 n⁶ * CH(A, B)` with probability `≥ 1 - 1 / n` (Appendix A, Lemma A.2,
repaired with the explicit `2 n³` scaling factor). -/
def coarseEst {d : ℕ} (n : ℕ) (A B : Finset (Fin d → ℝ)) (hB : B.Nonempty)
    (v : Fin d → ℝ) : ℝ :=
  2 * (n : ℝ) ^ 3 * projectedChamfer1D A B hB v

/-- Helper: measurable dot product `v ↦ v ⬝ᵥ u`. -/
private theorem measurable_dotProduct_right' {d : ℕ} (u : Fin d → ℝ) :
    Measurable fun v : Fin d → ℝ ↦ v ⬝ᵥ u := by
  unfold dotProduct
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    (measurable_pi_apply j).mul measurable_const

/-- **Lemma A.2 (`lemma_coarse_estimate`, Appendix A, L1090–1100)**:
For `n ≥ 2` and finite sets `A, B ⊂ ℝ^d` with `|A| ≤ n`, `|B| ≤ n`, and `B` nonempty, sampling
a single Cauchy vector `v ~ cauchyVecMeasure d` yields `est := coarseEst n A B hB v` satisfying
`CH(A, B) ≤ est ≤ 4 n⁶ * CH(A, B)` with probability at least `1 - 1 / n`. -/
theorem lemma_coarse_estimate {n d : ℕ} (hn : 2 ≤ n)
    (A B : Finset (Fin d → ℝ)) (hB : B.Nonempty)
    (hA_card : A.card ≤ n) (hB_card : B.card ≤ n) :
    1 - 1 / (n : ℝ) ≤
      (cauchyVecMeasure d).real
        {v : Fin d → ℝ |
          chamferDist A B hB ≤ coarseEst n A B hB v ∧
          coarseEst n A B hB v ≤ 4 * (n : ℝ) ^ 6 * chamferDist A B hB} := by
  have : IsProbabilityMeasure (cauchyVecMeasure d) := isProbabilityMeasure_cauchyVecMeasure d
  set μ := cauchyVecMeasure d
  set T : ℝ := 2 * (n : ℝ) ^ 3
  have hT_pos : 0 < T := by positivity
  let BadPair : (Fin d → ℝ) → (Fin d → ℝ) → Set (Fin d → ℝ) := fun a b ↦
    {v | |v ⬝ᵥ (a - b)| < l1Dist a b / T ∨ T * l1Dist a b < |v ⬝ᵥ (a - b)|}
  have hBad_meas : ∀ a b : Fin d → ℝ, MeasurableSet (BadPair a b) := fun a b ↦ by
    have hm := continuous_abs.measurable.comp (measurable_dotProduct_right' (a - b))
    exact (measurableSet_lt hm measurable_const).union (measurableSet_lt measurable_const hm)
  have hBad_le : ∀ a b : Fin d → ℝ, μ.real (BadPair a b) ≤ 1 / (n : ℝ) ^ 3 := by
    intro a b
    by_cases hab : a = b
    · subst hab
      have hempty : BadPair a a = ∅ := by
        ext v; simp [BadPair, l1Dist_self]
      rw [hempty, measureReal_empty]
      positivity
    · have hdist_pos : 0 < l1Dist a b := l1Dist_pos.mpr hab
      let S : Set ℝ := {u | |u| < l1Dist a b / T ∨ T * l1Dist a b < |u|}
      have hS_meas : MeasurableSet S :=
        (measurableSet_lt continuous_abs.measurable measurable_const).union
          (measurableSet_lt measurable_const continuous_abs.measurable)
      have hpre : BadPair a b = (fun v ↦ v ⬝ᵥ (a - b)) ⁻¹' S := rfl
      have h1 : μ.real (BadPair a b) = (μ.map (fun v ↦ v ⬝ᵥ (a - b))).real S := by
        rw [Measure.real_def, Measure.real_def,
          Measure.map_apply (measurable_dotProduct_right' (a - b)) hS_meas, hpre]
      rw [h1, cauchyVecMeasure_map_dotProduct_eq, Measure.real_def,
        Measure.map_apply (measurable_const_mul (l1Dist a b)) hS_meas, ← Measure.real_def]
      have hpre2 : (fun z : ℝ ↦ l1Dist a b * z) ⁻¹' S =
          {z : ℝ | |z| < 1 / T ∨ T < |z|} := by
        ext z
        simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, abs_mul, abs_of_pos hdist_pos]
        constructor <;> rintro (h | h)
        · left
          rw [lt_div_iff₀ hT_pos] at h ⊢
          have h1 : l1Dist a b * (|z| * T) < l1Dist a b * 1 := by linarith
          exact lt_of_mul_lt_mul_left h1 hdist_pos.le
        · right
          have h1 : l1Dist a b * T < l1Dist a b * |z| := by linarith
          exact lt_of_mul_lt_mul_left h1 hdist_pos.le
        · left
          rw [lt_div_iff₀ hT_pos] at h ⊢
          nlinarith
        · right; nlinarith
      rw [hpre2]
      have htail := cauchyMeasure_two_sided_tail_le hT_pos
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hbd : 4 / (Real.pi * T) ≤ 1 / (n : ℝ) ^ 3 := by
        dsimp only [T]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hn3_pos : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
        nlinarith
      exact le_trans htail hbd
  let BadAll : Set (Fin d → ℝ) := ⋃ p ∈ A ×ˢ B, BadPair p.1 p.2
  have hBadAll_meas : MeasurableSet BadAll :=
    Finset.measurableSet_biUnion (A ×ˢ B) fun p _ ↦ hBad_meas p.1 p.2
  have hBadAll_le : μ.real BadAll ≤ 1 / (n : ℝ) := by
    have hunion := measureReal_biUnion_finset_le (μ := μ) (A ×ˢ B) (fun p ↦ BadPair p.1 p.2)
    have hsum_le : ∑ p ∈ A ×ˢ B, μ.real (BadPair p.1 p.2) ≤
        ((A ×ˢ B).card : ℝ) * (1 / (n : ℝ) ^ 3) := by
      calc ∑ p ∈ A ×ˢ B, μ.real (BadPair p.1 p.2)
          ≤ ∑ _p ∈ A ×ˢ B, (1 / (n : ℝ) ^ 3) := Finset.sum_le_sum fun p _ ↦ hBad_le p.1 p.2
        _ = ((A ×ˢ B).card : ℝ) * (1 / (n : ℝ) ^ 3) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : ((A ×ˢ B).card : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [Finset.card_product, Nat.cast_mul, sq]
      exact mul_le_mul (by exact_mod_cast hA_card) (by exact_mod_cast hB_card)
        (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hfin : (n : ℝ) ^ 2 * (1 / (n : ℝ) ^ 3) = 1 / (n : ℝ) := by
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      field_simp
    calc μ.real BadAll
        ≤ ∑ p ∈ A ×ˢ B, μ.real (BadPair p.1 p.2) := hunion
      _ ≤ ((A ×ˢ B).card : ℝ) * (1 / (n : ℝ) ^ 3) := hsum_le
      _ ≤ (n : ℝ) ^ 2 * (1 / (n : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 1 / (n : ℝ) := hfin
  have hsub : BadAllᶜ ⊆ {v : Fin d → ℝ |
      chamferDist A B hB ≤ coarseEst n A B hB v ∧
      coarseEst n A B hB v ≤ 4 * (n : ℝ) ^ 6 * chamferDist A B hB} := by
    intro v hv
    have hpair : ∀ a ∈ A, ∀ b ∈ B,
        l1Dist a b / T ≤ |v ⬝ᵥ a - v ⬝ᵥ b| ∧ |v ⬝ᵥ a - v ⬝ᵥ b| ≤ T * l1Dist a b := by
      intro a ha b hb
      have hnot : v ∉ BadPair a b := fun hmem ↦ by
        apply hv
        exact Set.mem_biUnion (x := (a, b)) (Finset.mem_product.mpr ⟨ha, hb⟩) hmem
      simp only [BadPair, Set.mem_ofPred_eq, not_or, not_lt] at hnot
      have hdot : v ⬝ᵥ (a - b) = v ⬝ᵥ a - v ⬝ᵥ b := dotProduct_sub v a b
      rw [hdot] at hnot
      exact hnot
    have hopt_lo : ∀ a ∈ A,
        optDist B hB a / T ≤ B.inf' hB (fun b ↦ |v ⬝ᵥ a - v ⬝ᵥ b|) := by
      intro a ha
      refine Finset.le_inf' hB _ fun b hb ↦ ?_
      exact le_trans (div_le_div_of_nonneg_right (optDist_le hB a hb) hT_pos.le) (hpair a ha b hb).1
    have hopt_hi : ∀ a ∈ A,
        B.inf' hB (fun b ↦ |v ⬝ᵥ a - v ⬝ᵥ b|) ≤ T * optDist B hB a := by
      intro a ha
      obtain ⟨bStar, hbStar_mem, hbStar_eq⟩ := exists_nearestNeighbor B hB a
      calc B.inf' hB (fun b ↦ |v ⬝ᵥ a - v ⬝ᵥ b|)
          ≤ |v ⬝ᵥ a - v ⬝ᵥ bStar| := Finset.inf'_le _ hbStar_mem
        _ ≤ T * l1Dist a bStar := (hpair a ha bStar hbStar_mem).2
        _ = T * optDist B hB a := by rw [hbStar_eq]
    have hsum_lo : chamferDist A B hB / T ≤ projectedChamfer1D A B hB v := by
      unfold projectedChamfer1D
      rw [chamferDist_eq_sum, Finset.sum_div]
      exact Finset.sum_le_sum fun a ha ↦ hopt_lo a ha
    have hsum_hi : projectedChamfer1D A B hB v ≤ T * chamferDist A B hB := by
      unfold projectedChamfer1D
      rw [chamferDist_eq_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun a ha ↦ hopt_hi a ha
    dsimp only [Set.mem_ofPred_eq]
    unfold coarseEst
    constructor
    · have h1 := mul_le_mul_of_nonneg_left hsum_lo hT_pos.le
      rw [mul_div_cancel₀ _ hT_pos.ne'] at h1
      exact h1
    · have h1 := mul_le_mul_of_nonneg_left hsum_hi hT_pos.le
      have hT2 : T * (T * chamferDist A B hB) = 4 * (n : ℝ) ^ 6 * chamferDist A B hB := by
        dsimp only [T]; ring
      linarith
  have h1 := measureReal_mono (μ := μ) hsub
  rw [probReal_compl_eq_one_sub hBadAll_meas] at h1
  linarith

/-- Operation count of the Appendix A Lemma A.2 coarse-estimate algorithm:
`2 n` inner products (`2 n d`) + `[AHN95]` sorting (`sortCost`) + linear adjacent scan (`2 n`). -/
def coarseEstTotalCost (n d sortCost : ℕ) : ℕ :=
  2 * n * d + sortCost + 2 * n

/-- **Lemma A.2 Runtime (`coarseEst_time`, Appendix A, L1098–1100)**:
With `[AHN95]` `O(n log log n)` integer sorting (`sortCost ≤ C_sort * n * (log log n + 1)`),
`coarseEstTotalCost` is `O(n d + n log log n)`. -/
theorem coarseEst_time {n d sortCost : ℕ} {C_sort : ℝ} (hn : 3 ≤ n) (hd : 1 ≤ d) (hC : 0 < C_sort)
    (hsort : (sortCost : ℝ) ≤ C_sort * (n : ℝ) * (Real.log (Real.log n) + 1)) :
    (coarseEstTotalCost n d sortCost : ℝ) ≤
      (4 + C_sort) * ((n : ℝ) * (d : ℝ) + (n : ℝ) * (Real.log (Real.log n) + 1)) := by
  unfold coarseEstTotalCost
  push_cast
  have hlogn_ge1 : (1 : ℝ) ≤ Real.log n := by
    have h3 : Real.exp 1 ≤ (n : ℝ) := by
      have h1 := Real.exp_one_lt_d9
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log n := Real.log_le_log (Real.exp_pos 1) h3
  have hloglog_nn : 0 ≤ Real.log (Real.log n) := Real.log_nonneg hlogn_ge1
  have hnd : (n : ℝ) ≤ (n : ℝ) * (d : ℝ) := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  nlinarith

/-! ### Claim A.1 (Lemma A.3 of `[BIJ24]`): Unconditional Bounded-Integer Precision Reduction -/

/-- Product probability measure of `d` i.i.d. `Uniform([0, M))` random grid shifts
(reusing `Cslib.Probability.uniformInterval` from `CslibFrontier`). -/
noncomputable def gridShiftMeasure (d : ℕ) (M : ℝ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ Cslib.Probability.uniformInterval M

/-- `gridShiftMeasure d M` is a probability measure whenever `0 < M`. -/
theorem isProbabilityMeasure_gridShiftMeasure (d : ℕ) {M : ℝ} (hM : 0 < M) :
    IsProbabilityMeasure (gridShiftMeasure d M) := by
  have : IsProbabilityMeasure (Cslib.Probability.uniformInterval M) :=
    Cslib.Probability.isProbabilityMeasure_uniformInterval hM
  unfold gridShiftMeasure
  infer_instance

/-- Random shifted `M`-grid cell identifier `c_j(x) = ⌊(x_j + u_j) / M⌋`. -/
noncomputable def gridCell {d : ℕ} (M : ℝ) (u x : Fin d → ℝ) : Fin d → ℤ :=
  fun j ↦ ⌊(x j + u j) / M⌋

/-- Single-coordinate cell-split probability under `gridShiftMeasure d M`:
`Pr[⌊(x_j + u_j)/M⌋ ≠ ⌊(y_j + u_j)/M⌋] ≤ |x_j - y_j| / M`. -/
private theorem gridCell_coord_ne_le {d : ℕ} {M : ℝ} (hM : 0 < M) (x y : Fin d → ℝ) (j : Fin d) :
    (gridShiftMeasure d M).real {u : Fin d → ℝ | gridCell M u x j ≠ gridCell M u y j} ≤
      |x j - y j| / M := by
  have : IsProbabilityMeasure (Cslib.Probability.uniformInterval M) :=
    Cslib.Probability.isProbabilityMeasure_uniformInterval hM
  have : IsProbabilityMeasure (gridShiftMeasure d M) := isProbabilityMeasure_gridShiftMeasure d hM
  let S : Set ℝ := {z : ℝ | ⌊(x j + z) / M⌋ ≠ ⌊(y j + z) / M⌋}
  have hS_meas : MeasurableSet S := by
    have hf1 : Measurable fun z : ℝ ↦ ⌊(x j + z) / M⌋ :=
      Int.measurable_floor.comp ((measurable_const.add measurable_id).div_const M)
    have hf2 : Measurable fun z : ℝ ↦ ⌊(y j + z) / M⌋ :=
      Int.measurable_floor.comp ((measurable_const.add measurable_id).div_const M)
    exact (measurableSet_eq_fun hf1 hf2).compl
  have hmp : MeasurePreserving (Function.eval j) (gridShiftMeasure d M)
      (Cslib.Probability.uniformInterval M) :=
    MeasureTheory.measurePreserving_eval (μ :=
      fun _ : Fin d ↦ Cslib.Probability.uniformInterval M) j
  have hpre : {u : Fin d → ℝ | gridCell M u x j ≠ gridCell M u y j} =
      (Function.eval j) ⁻¹' S := rfl
  rw [hpre, Measure.real_def, hmp.measure_preimage hS_meas.nullMeasurableSet, ← Measure.real_def]
  have hcompl : S = ({z : ℝ | ⌊(x j + z) / M⌋ = ⌊(y j + z) / M⌋})ᶜ := by ext z; simp [S]
  have hm_eq : MeasurableSet {z : ℝ | ⌊(x j + z) / M⌋ = ⌊(y j + z) / M⌋} :=
    measurableSet_eq_fun
      (Int.measurable_floor.comp ((measurable_const.add measurable_id).div_const M))
      (Int.measurable_floor.comp ((measurable_const.add measurable_id).div_const M))
  rw [hcompl, probReal_compl_eq_one_sub hm_eq]
  have hfloor := Cslib.Probability.measureReal_uniformInterval_floor_eq hM (x j) (y j)
  rw [hfloor]
  have hmax : 1 - |x j - y j| / M ≤ max 0 (1 - |x j - y j| / M) := le_max_right _ _
  linarith

/-- Occupied `M`-grid cells of `A ∪ B` under shift `u`. -/
noncomputable def gridOccupiedCells {nA nB d : ℕ} (M : ℝ) (u : Fin d → ℝ)
    (A : Fin nA → Fin d → ℝ) (B : Fin nB → Fin d → ℝ) : Finset (Fin d → ℤ) :=
  (Finset.univ.image fun i : Fin nA ↦ gridCell M u (A i)) ∪
  (Finset.univ.image fun j : Fin nB ↦ gridCell M u (B j))

/-- Injective index assignment on `gridOccupiedCells M u A B` taking values in
`{0, ..., |gridOccupiedCells| - 1}`. -/
noncomputable def gridCellIdx {nA nB d : ℕ} (M : ℝ) (u : Fin d → ℝ)
    (A : Fin nA → Fin d → ℝ) (B : Fin nB → Fin d → ℝ) (c : Fin d → ℤ) : ℕ :=
  let C := gridOccupiedCells M u A B
  let enum : {x // x ∈ C} ≃ Fin C.card := Fintype.equivFinOfCardEq (Fintype.card_coe C)
  if hc : c ∈ C then (enum ⟨c, hc⟩).val else 0

/-- Cell-relocation map packing each occupied `M`-grid cell of `A ∪ B` at separation `2 M` along
coordinate `0` (preserving intra-cell `ℓ₁` distances and separating distinct cells by `≥ M`). -/
noncomputable def gridRelocate {nA nB d : ℕ} (M : ℝ) (u : Fin d → ℝ)
    (A : Fin nA → Fin d → ℝ) (B : Fin nB → Fin d → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  let c := gridCell M u x
  let idx := gridCellIdx M u A B c
  fun j ↦
    let frac := (x j + u j) - (c j : ℝ) * M
    if j.val = 0 then (2 * (idx : ℝ)) * M + frac else frac

/-- Randomized shifted-grid integer snapping map `x ↦ (⌊gridRelocate M u A B x j / Δ⌋ + 1)`
producing integer coordinates in `{1, ..., U}^d` for Claim A.1 (`[BIJ24]` Lemma A.3). -/
noncomputable def gridSnap {nA nB d : ℕ} (M Δ : ℝ) (u : Fin d → ℝ)
    (A : Fin nA → Fin d → ℝ) (B : Fin nB → Fin d → ℝ) (x : Fin d → ℝ) : Fin d → ℤ :=
  fun j ↦ ⌊gridRelocate M u A B x j / Δ⌋ + 1

/-- Indexed Chamfer distance `∑ i : Fin nA, optDist (image B) (A i)` (preserving multiplicities
under snapping maps that may identify distinct points). -/
noncomputable def chamferDistIndexed {nA nB d : ℕ} (A : Fin nA → Fin d → ℝ)
    (B : Fin nB → Fin d → ℝ) (hB : (Finset.univ.image B).Nonempty) : ℝ :=
  ∑ i : Fin nA, optDist (Finset.univ.image B) hB (A i)

/-- Explicit sum formula for `chamferDistIndexed`. -/
theorem chamferDistIndexed_eq_sum {nA nB d : ℕ} (A : Fin nA → Fin d → ℝ)
    (B : Fin nB → Fin d → ℝ) (hB : (Finset.univ.image B).Nonempty) :
    chamferDistIndexed A B hB = ∑ i : Fin nA, optDist (Finset.univ.image B) hB (A i) := by rfl

/-- **Claim A.1 (`claim_precision_reduction`, Lemma A.3 of `[BIJ24]`, Appendix A, L1079–1086)**:
Proved unconditionally under standard Lean axioms. Given arbitrary real-coordinate point families
`A : Fin nA → ℝ^d`, `B : Fin nB → ℝ^d` (`nA ≤ n`, `nB ≤ n`, `1 ≤ n`, `1 ≤ d`, `0 < CH`),
`0 < ε ≤ 1`, and a coarse estimate `est` satisfying `CH ≤ est ≤ P_ratio * CH` (`1 ≤ P_ratio`),
with probability `≥ 99 / 100` over the random shifted grid `u ~ gridShiftMeasure d (100 est)`,
the snapped integer instance `A_int i := gridSnap M Δ u A B (A i)`,
`B_int j := gridSnap M Δ u A B (B j)` (with `U = ⌈1600 n² d P_ratio / ε⌉ + 1` and
`Δ = ε * est / (4 n d P_ratio) > 0`) satisfies:
1. All coordinates lie in `{1, ..., U}`;
2. `|Δ * CH(A_int, B_int) - CH(A, B)| ≤ (ε / 4) * CH(A, B)`;
3. Consequently, ANY `(1 ± ε / 4)`-approximation `est_int` to `CH(A_int, B_int)` scales to a
   `(1 ± ε)`-approximation `(1 - ε) * CH(A, B) ≤ Δ * est_int ≤ (1 + ε) * CH(A, B)`. -/
theorem claim_precision_reduction {n nA nB d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hnA : nA ≤ n) (hnB : nB ≤ n) (hnB_pos : 1 ≤ nB)
    {ε P_ratio est : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hP : 1 ≤ P_ratio)
    (A : Fin nA → Fin d → ℝ) (B : Fin nB → Fin d → ℝ)
    (hB : (Finset.univ.image B).Nonempty)
    (hCH : 0 < chamferDistIndexed A B hB)
    (hest_lo : chamferDistIndexed A B hB ≤ est)
    (hest_hi : est ≤ P_ratio * chamferDistIndexed A B hB) :
    let M : ℝ := 100 * est
    let Δ : ℝ := ε * est / (4 * (n : ℝ) * (d : ℝ) * P_ratio)
    let U : ℕ := Nat.ceil (1600 * (n : ℝ) ^ 2 * (d : ℝ) * P_ratio / ε) + 1
    (99 / 100 : ℝ) ≤
      (gridShiftMeasure d M).real
        {u : Fin d → ℝ |
          let A_int : Fin nA → Fin d → ℤ := fun i ↦ gridSnap M Δ u A B (A i)
          let B_int : Fin nB → Fin d → ℤ := fun j ↦ gridSnap M Δ u A B (B j)
          (∀ i j, 1 ≤ A_int i j ∧ A_int i j ≤ (U : ℤ)) ∧
          (∀ i j, 1 ≤ B_int i j ∧ B_int i j ≤ (U : ℤ)) ∧
          let As_r : Fin nA → Fin d → ℝ := fun i j ↦ (A_int i j : ℝ)
          let Bs_r : Fin nB → Fin d → ℝ := fun i j ↦ (B_int i j : ℝ)
          have hBs_r : (Finset.univ.image Bs_r).Nonempty :=
            ⟨Bs_r ⟨0, hnB_pos⟩, Finset.mem_image_of_mem Bs_r (Finset.mem_univ _)⟩
          |Δ * chamferDistIndexed As_r Bs_r hBs_r - chamferDistIndexed A B hB| ≤
            (ε / 4) * chamferDistIndexed A B hB ∧
          ∀ est_int : ℝ,
            (1 - ε / 4) * chamferDistIndexed As_r Bs_r hBs_r ≤ est_int →
            est_int ≤ (1 + ε / 4) * chamferDistIndexed As_r Bs_r hBs_r →
            (1 - ε) * chamferDistIndexed A B hB ≤ Δ * est_int ∧
            Δ * est_int ≤ (1 + ε) * chamferDistIndexed A B hB} := by
  intro M Δ U
  have hest_pos : 0 < est := lt_of_lt_of_le hCH hest_lo
  have hM_pos : 0 < M := by positivity
  have hΔ_pos : 0 < Δ := by positivity
  have : IsProbabilityMeasure (gridShiftMeasure d M) :=
    isProbabilityMeasure_gridShiftMeasure d hM_pos
  set μ := gridShiftMeasure d M
  -- Pick a nearest neighbor b*(i) ∈ B for each i : Fin nA
  have hnn_ex : ∀ i : Fin nA, ∃ j : Fin nB,
      l1Dist (A i) (B j) = optDist (Finset.univ.image B) hB (A i) := by
    intro i
    obtain ⟨b, hb_mem, hb_eq⟩ := exists_nearestNeighbor (Finset.univ.image B) hB (A i)
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb_mem
    exact ⟨j, hb_eq⟩
  choose bStar hbStar using hnn_ex
  -- Good event: every A i shares its M-cell with B (bStar i) AND u j ∈ [0, M)
  let BadSplit : Set (Fin d → ℝ) :=
    ⋃ i ∈ (Finset.univ : Finset (Fin nA)),
      ⋃ j ∈ (Finset.univ : Finset (Fin d)),
        {u : Fin d → ℝ | gridCell M u (A i) j ≠ gridCell M u (B (bStar i)) j}
  have hBadSplit_meas : MeasurableSet BadSplit := by
    refine Finset.measurableSet_biUnion Finset.univ fun i _ ↦
      Finset.measurableSet_biUnion Finset.univ fun j _ ↦ ?_
    have hf1 : Measurable fun u : Fin d → ℝ ↦ ⌊(A i j + u j) / M⌋ :=
      Int.measurable_floor.comp
        ((show Measurable fun u : Fin d → ℝ ↦ A i j + u j from
          measurable_const.add (measurable_pi_apply j)).div_const M)
    have hf2 : Measurable fun u : Fin d → ℝ ↦ ⌊(B (bStar i) j + u j) / M⌋ :=
      Int.measurable_floor.comp
        ((show Measurable fun u : Fin d → ℝ ↦ B (bStar i) j + u j from
          measurable_const.add (measurable_pi_apply j)).div_const M)
    exact (measurableSet_eq_fun hf1 hf2).compl
  have hBadSplit_le : μ.real BadSplit ≤ 1 / 100 := by
    have h1 := measureReal_biUnion_finset_le (μ := μ) (Finset.univ : Finset (Fin nA))
      (fun i ↦ ⋃ j ∈ (Finset.univ : Finset (Fin d)),
        {u : Fin d → ℝ | gridCell M u (A i) j ≠ gridCell M u (B (bStar i)) j})
    have h2 : ∀ i : Fin nA,
        μ.real (⋃ j ∈ (Finset.univ : Finset (Fin d)),
          {u : Fin d → ℝ | gridCell M u (A i) j ≠ gridCell M u (B (bStar i)) j}) ≤
        optDist (Finset.univ.image B) hB (A i) / M := by
      intro i
      have hsub := measureReal_biUnion_finset_le (μ := μ) (Finset.univ : Finset (Fin d))
        (fun j ↦ {u : Fin d → ℝ | gridCell M u (A i) j ≠ gridCell M u (B (bStar i)) j})
      have hsum : ∑ j : Fin d, μ.real
            {u : Fin d → ℝ | gridCell M u (A i) j ≠ gridCell M u (B (bStar i)) j} ≤
          l1Dist (A i) (B (bStar i)) / M := by
        rw [l1Dist_eq_sum, Finset.sum_div]
        exact Finset.sum_le_sum fun j _ ↦ gridCell_coord_ne_le hM_pos (A i) (B (bStar i)) j
      rw [hbStar i] at hsum
      exact le_trans hsub hsum
    calc μ.real BadSplit
        ≤ ∑ i : Fin nA, μ.real (⋃ j ∈ (Finset.univ : Finset (Fin d)),
            {u : Fin d → ℝ | gridCell M u (A i) j ≠ gridCell M u (B (bStar i)) j}) := h1
      _ ≤ ∑ i : Fin nA, optDist (Finset.univ.image B) hB (A i) / M :=
          Finset.sum_le_sum fun i _ ↦ h2 i
      _ = chamferDistIndexed A B hB / M := (Finset.sum_div _ _ _).symm
      _ ≤ est / (100 * est) := div_le_div_of_nonneg_right hest_lo hM_pos.le
      _ = 1 / 100 := by field_simp
  -- On BadSplitᶜ, the explicit relocated & snapped bounded integer instance satisfies (1)-(3)!
  have hsub : BadSplitᶜ ⊆ {u : Fin d → ℝ |
      let A_int : Fin nA → Fin d → ℤ := fun i ↦ gridSnap M Δ u A B (A i)
      let B_int : Fin nB → Fin d → ℤ := fun j ↦ gridSnap M Δ u A B (B j)
      (∀ i j, 1 ≤ A_int i j ∧ A_int i j ≤ (U : ℤ)) ∧
      (∀ i j, 1 ≤ B_int i j ∧ B_int i j ≤ (U : ℤ)) ∧
      let As_r : Fin nA → Fin d → ℝ := fun i j ↦ (A_int i j : ℝ)
      let Bs_r : Fin nB → Fin d → ℝ := fun i j ↦ (B_int i j : ℝ)
      have hBs_r : (Finset.univ.image Bs_r).Nonempty :=
        ⟨Bs_r ⟨0, hnB_pos⟩, Finset.mem_image_of_mem Bs_r (Finset.mem_univ _)⟩
      |Δ * chamferDistIndexed As_r Bs_r hBs_r - chamferDistIndexed A B hB| ≤
        (ε / 4) * chamferDistIndexed A B hB ∧
      ∀ est_int : ℝ,
        (1 - ε / 4) * chamferDistIndexed As_r Bs_r hBs_r ≤ est_int →
        est_int ≤ (1 + ε / 4) * chamferDistIndexed As_r Bs_r hBs_r →
        (1 - ε) * chamferDistIndexed A B hB ≤ Δ * est_int ∧
        Δ * est_int ≤ (1 + ε) * chamferDistIndexed A B hB} := by
    intro u hu
    have hsame_cell : ∀ i : Fin nA, gridCell M u (A i) = gridCell M u (B (bStar i)) := by
      intro i
      funext j
      by_contra hne
      exact hu (Set.mem_biUnion (Finset.mem_univ i)
        (Set.mem_biUnion (Finset.mem_univ j) hne))
    -- Occupied cells C := gridOccupiedCells M u A B; |C| ≤ nA + nB ≤ 2 n
    let C : Finset (Fin d → ℤ) := gridOccupiedCells M u A B
    have hC_card : C.card ≤ 2 * n := by
      classical
      calc C.card
          ≤ (Finset.univ.image fun i : Fin nA ↦ gridCell M u (A i)).card +
            (Finset.univ.image fun j : Fin nB ↦ gridCell M u (B j)).card := Finset.card_union_le _ _
        _ ≤ nA + nB := by
            have h1 := Finset.card_image_le (f := fun i : Fin nA ↦ gridCell M u (A i))
              (s := Finset.univ)
            have h2 := Finset.card_image_le (f := fun j : Fin nB ↦ gridCell M u (B j))
              (s := Finset.univ)
            simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
            omega
        _ ≤ 2 * n := by omega
    let cellIdx : (Fin d → ℤ) → ℕ := gridCellIdx M u A B
    have hcellIdx_lt : ∀ c ∈ C, cellIdx c < 2 * n := fun c hc ↦ by
      dsimp only [cellIdx]
      unfold gridCellIdx
      have hc' : c ∈ gridOccupiedCells M u A B := hc
      simp only [hc', ↓reduceDIte]
      exact lt_of_lt_of_le
        ((Fintype.equivFinOfCardEq (Fintype.card_coe (gridOccupiedCells M u A B))) ⟨c, hc'⟩).isLt
        hC_card
    have hcellIdx_inj : ∀ c₁ ∈ C, ∀ c₂ ∈ C, cellIdx c₁ = cellIdx c₂ → c₁ = c₂ := by
      intro c₁ hc₁ c₂ hc₂ heq
      dsimp only [cellIdx] at heq
      unfold gridCellIdx at heq
      have hc₁' : c₁ ∈ gridOccupiedCells M u A B := hc₁
      have hc₂' : c₂ ∈ gridOccupiedCells M u A B := hc₂
      simp only [hc₁', hc₂', ↓reduceDIte] at heq
      have hfin : (Fintype.equivFinOfCardEq (Fintype.card_coe (gridOccupiedCells M u A B)))
            ⟨c₁, hc₁'⟩ =
          (Fintype.equivFinOfCardEq (Fintype.card_coe (gridOccupiedCells M u A B)))
            ⟨c₂, hc₂'⟩ := Fin.ext heq
      exact congrArg Subtype.val
        ((Fintype.equivFinOfCardEq (Fintype.card_coe (gridOccupiedCells M u A B))).injective hfin)
    -- Relocated continuous point reloc x := gridRelocate M u A B x ∈ [0, 4 n M)^d
    let reloc : (Fin d → ℝ) → (Fin d → ℝ) := gridRelocate M u A B
    have hfrac_mem : ∀ (x : Fin d → ℝ) (j : Fin d),
        0 ≤ (x j + u j) - (gridCell M u x j : ℝ) * M ∧
        (x j + u j) - (gridCell M u x j : ℝ) * M < M := by
      intro x j
      dsimp only [gridCell]
      have h1 : (⌊(x j + u j) / M⌋ : ℝ) ≤ (x j + u j) / M := Int.floor_le _
      have h2 : (x j + u j) / M < (⌊(x j + u j) / M⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      have h1' := mul_le_mul_of_nonneg_right h1 hM_pos.le
      have h2' := mul_lt_mul_of_pos_right h2 hM_pos
      rw [div_mul_cancel₀ _ hM_pos.ne'] at h1' h2'
      constructor <;> linarith
    have hreloc_box : ∀ (x : Fin d → ℝ), gridCell M u x ∈ C → ∀ j : Fin d,
        0 ≤ reloc x j ∧ reloc x j < 4 * (n : ℝ) * M := by
      intro x hx j
      have ⟨hf0, hfM⟩ := hfrac_mem x j
      have hk_lt : (cellIdx (gridCell M u x) : ℝ) + 1 ≤ 2 * (n : ℝ) := by
        exact_mod_cast (hcellIdx_lt _ hx)
      dsimp only [reloc, gridRelocate]
      split_ifs
      · constructor
        · positivity
        · nlinarith
      · constructor
        · exact hf0
        · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
          nlinarith
    -- Same-cell pairs preserve l1Dist exactly; different-cell pairs have l1Dist ≥ M
    have hreloc_same : ∀ x y : Fin d → ℝ, gridCell M u x = gridCell M u y →
        l1Dist (reloc x) (reloc y) = l1Dist x y := by
      intro x y hceq
      rw [l1Dist_eq_sum, l1Dist_eq_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [reloc, gridRelocate]
      rw [hceq]
      split_ifs <;> congr 1 <;> ring
    have hreloc_diff : ∀ x y : Fin d → ℝ,
        gridCell M u x ∈ C → gridCell M u y ∈ C → gridCell M u x ≠ gridCell M u y →
        M ≤ l1Dist (reloc x) (reloc y) := by
      intro x y hxc hyc hne
      have hk_ne : cellIdx (gridCell M u x) ≠ cellIdx (gridCell M u y) := fun heq ↦
        hne (hcellIdx_inj _ hxc _ hyc heq)
      let j0 : Fin d := ⟨0, hd⟩
      have hle_sum : |reloc x j0 - reloc y j0| ≤ l1Dist (reloc x) (reloc y) := by
        rw [l1Dist_eq_sum]
        exact Finset.single_le_sum (f := fun j : Fin d ↦ |reloc x j - reloc y j|)
          (fun j _ ↦ abs_nonneg _) (Finset.mem_univ j0)
      have ⟨hfx0, hfxM⟩ := hfrac_mem x j0
      have ⟨hfy0, hfyM⟩ := hfrac_mem y j0
      have hcoord0 : M ≤ |reloc x j0 - reloc y j0| := by
        dsimp only [reloc, gridRelocate, j0]
        simp only [↓reduceIte]
        set kx := cellIdx (gridCell M u x)
        set ky := cellIdx (gridCell M u y)
        rcases Nat.lt_or_gt_of_ne hk_ne with hlt | hgt
        · have hle : (kx : ℝ) + 1 ≤ (ky : ℝ) := by exact_mod_cast hlt
          rw [le_abs]; right; nlinarith
        · have hle : (ky : ℝ) + 1 ≤ (kx : ℝ) := by exact_mod_cast hgt
          rw [le_abs]; left; nlinarith
      exact le_trans hcoord0 hle_sum
    -- Exact preservation of indexed Chamfer distance under reloc
    let A_rel : Fin nA → Fin d → ℝ := fun i ↦ reloc (A i)
    let B_rel : Fin nB → Fin d → ℝ := fun j ↦ reloc (B j)
    have hB_rel_ne : (Finset.univ.image B_rel).Nonempty :=
      ⟨B_rel ⟨0, hnB_pos⟩, Finset.mem_image_of_mem B_rel (Finset.mem_univ _)⟩
    have hreloc_opt : ∀ i : Fin nA,
        optDist (Finset.univ.image B_rel) hB_rel_ne (A_rel i) =
          optDist (Finset.univ.image B) hB (A i) := by
      intro i
      refine le_antisymm ?_ ?_
      · calc optDist (Finset.univ.image B_rel) hB_rel_ne (A_rel i)
            ≤ l1Dist (A_rel i) (B_rel (bStar i)) :=
              optDist_le hB_rel_ne (A_rel i) (Finset.mem_image_of_mem B_rel (Finset.mem_univ _))
          _ = l1Dist (A i) (B (bStar i)) := hreloc_same (A i) (B (bStar i)) (hsame_cell i)
          _ = optDist (Finset.univ.image B) hB (A i) := hbStar i
      · rw [optDist_eq_inf' (Finset.univ.image B_rel) hB_rel_ne (A_rel i)]
        refine Finset.le_inf' hB_rel_ne _ fun y hy ↦ ?_
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
        by_cases hc : gridCell M u (A i) = gridCell M u (B j)
        · rw [show l1Dist (A_rel i) (B_rel j) = l1Dist (A i) (B j) from hreloc_same _ _ hc]
          exact optDist_le hB (A i) (Finset.mem_image_of_mem B (Finset.mem_univ j))
        · have hAi_C : gridCell M u (A i) ∈ C :=
            Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          have hBj_C : gridCell M u (B j) ∈ C :=
            Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
          have hM_le : M ≤ l1Dist (A_rel i) (B_rel j) := hreloc_diff _ _ hAi_C hBj_C hc
          have hopt_le_CH : optDist (Finset.univ.image B) hB (A i) ≤ chamferDistIndexed A B hB :=
            Finset.single_le_sum (fun k _ ↦ optDist_nonneg _ hB (A k)) (Finset.mem_univ i)
          linarith
    have hreloc_CH : chamferDistIndexed A_rel B_rel hB_rel_ne = chamferDistIndexed A B hB :=
      Finset.sum_congr rfl fun i _ ↦ hreloc_opt i
    -- Snap every relocated coordinate to ℤ via gridSnap M Δ u A B
    let A_int : Fin nA → Fin d → ℤ := fun i ↦ gridSnap M Δ u A B (A i)
    let B_int : Fin nB → Fin d → ℤ := fun j ↦ gridSnap M Δ u A B (B j)
    have hU_ge : 4 * (n : ℝ) * M / Δ ≤ (U : ℝ) - 1 := by
      have hrat : 4 * (n : ℝ) * M / Δ = 1600 * (n : ℝ) ^ 2 * (d : ℝ) * P_ratio / ε := by
        dsimp only [M, Δ]
        have hest_ne : est ≠ 0 := hest_pos.ne'
        have hn_ne : (n : ℝ) ≠ 0 := by positivity
        have hd_ne : (d : ℝ) ≠ 0 := by positivity
        have hP_ne : P_ratio ≠ 0 := by positivity
        have hε_ne : ε ≠ 0 := hε0.ne'
        field_simp; ring
      dsimp only [U]
      push_cast
      rw [hrat]
      linarith [Nat.le_ceil (1600 * (n : ℝ) ^ 2 * (d : ℝ) * P_ratio / ε)]
    have hsnap_box : ∀ (y : Fin d → ℝ), (∀ j, 0 ≤ y j ∧ y j < 4 * (n : ℝ) * M) →
        ∀ j : Fin d, 1 ≤ ⌊y j / Δ⌋ + 1 ∧ ⌊y j / Δ⌋ + 1 ≤ (U : ℤ) := by
      intro y hy j
      have ⟨hy0, hyM⟩ := hy j
      have hfl0 : (0 : ℤ) ≤ ⌊y j / Δ⌋ := Int.floor_nonneg.mpr (div_nonneg hy0 hΔ_pos.le)
      have hfl_lt : (⌊y j / Δ⌋ : ℝ) ≤ (U : ℝ) - 1 :=
        le_trans (Int.floor_le _) (le_trans (div_le_div_of_nonneg_right hyM.le hΔ_pos.le) hU_ge)
      have hfl_le : ⌊y j / Δ⌋ + 1 ≤ (U : ℤ) := by
        have h1 : ((⌊y j / Δ⌋ + 1 : ℤ) : ℝ) ≤ (U : ℝ) := by push_cast; linarith
        exact_mod_cast h1
      exact ⟨by omega, hfl_le⟩
    refine ⟨fun i j ↦ hsnap_box (A_rel i)
        (hreloc_box (A i)
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))) j,
      fun i j ↦ hsnap_box (B_rel i)
        (hreloc_box (B i)
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))) j,
      ?_⟩
    intro As_r Bs_r hBs_r
    -- Rounding error per coordinate is < Δ, so pairwise l1Dist changes by ≤ d * Δ!
    have hsnap_dist : ∀ (i : Fin nA) (j : Fin nB),
        |Δ * l1Dist (As_r i) (Bs_r j) - l1Dist (A_rel i) (B_rel j)| ≤ (d : ℝ) * Δ := by
      intro i j
      have hscale : Δ * l1Dist (As_r i) (Bs_r j) =
          ∑ k : Fin d, |Δ * As_r i k - Δ * Bs_r j k| := by
        rw [l1Dist_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← mul_sub, abs_mul, abs_of_pos hΔ_pos]
      rw [hscale, l1Dist_eq_sum, ← Finset.sum_sub_distrib]
      have hcoord : ∀ k : Fin d,
          abs (|Δ * As_r i k - Δ * Bs_r j k| - |A_rel i k - B_rel j k|) ≤ Δ := by
        intro k
        have htri := abs_abs_sub_abs_le_abs_sub (Δ * As_r i k - Δ * Bs_r j k)
          (A_rel i k - B_rel j k)
        have hA_err : 0 ≤ (A_rel i k - (⌊A_rel i k / Δ⌋ : ℝ) * Δ) ∧
            (A_rel i k - (⌊A_rel i k / Δ⌋ : ℝ) * Δ) < Δ := by
          have h1 := Int.floor_le (A_rel i k / Δ)
          have h2 := Int.lt_floor_add_one (A_rel i k / Δ)
          have h1' := mul_le_mul_of_nonneg_right h1 hΔ_pos.le
          have h2' := mul_lt_mul_of_pos_right h2 hΔ_pos
          rw [div_mul_cancel₀ _ hΔ_pos.ne'] at h1' h2'
          constructor <;> linarith
        have hB_err : 0 ≤ (B_rel j k - (⌊B_rel j k / Δ⌋ : ℝ) * Δ) ∧
            (B_rel j k - (⌊B_rel j k / Δ⌋ : ℝ) * Δ) < Δ := by
          have h1 := Int.floor_le (B_rel j k / Δ)
          have h2 := Int.lt_floor_add_one (B_rel j k / Δ)
          have h1' := mul_le_mul_of_nonneg_right h1 hΔ_pos.le
          have h2' := mul_lt_mul_of_pos_right h2 hΔ_pos
          rw [div_mul_cancel₀ _ hΔ_pos.ne'] at h1' h2'
          constructor <;> linarith
        have hdiff_eq : (Δ * As_r i k - Δ * Bs_r j k) - (A_rel i k - B_rel j k) =
            (B_rel j k - (⌊B_rel j k / Δ⌋ : ℝ) * Δ) -
            (A_rel i k - (⌊A_rel i k / Δ⌋ : ℝ) * Δ) := by
          dsimp only [As_r, Bs_r, A_int, B_int, gridSnap, A_rel, B_rel, reloc]
          push_cast; ring
        have habs_le : |(Δ * As_r i k - Δ * Bs_r j k) - (A_rel i k - B_rel j k)| ≤ Δ := by
          rw [hdiff_eq, abs_le]; constructor <;> linarith
        exact le_trans htri habs_le
      calc |∑ k : Fin d, (|Δ * As_r i k - Δ * Bs_r j k| - |A_rel i k - B_rel j k|)|
          ≤ ∑ k : Fin d, abs (|Δ * As_r i k - Δ * Bs_r j k| - |A_rel i k - B_rel j k|) :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin d, Δ := Finset.sum_le_sum fun k _ ↦ hcoord k
        _ = (d : ℝ) * Δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hopt_err : ∀ i : Fin nA,
        |Δ * optDist (Finset.univ.image Bs_r) hBs_r (As_r i) -
          optDist (Finset.univ.image B_rel) hB_rel_ne (A_rel i)| ≤ (d : ℝ) * Δ := by
      intro i
      rw [abs_le]
      constructor
      · obtain ⟨bs, hbs_mem, hbs_eq⟩ :=
        exists_nearestNeighbor (Finset.univ.image Bs_r) hBs_r (As_r i)
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hbs_mem
        have hrel_le : optDist (Finset.univ.image B_rel) hB_rel_ne (A_rel i) ≤
            l1Dist (A_rel i) (B_rel j) :=
          optDist_le hB_rel_ne (A_rel i) (Finset.mem_image_of_mem B_rel (Finset.mem_univ j))
        have hd_err := (abs_le.mp (hsnap_dist i j)).1
        rw [← hbs_eq]; linarith
      · obtain ⟨br, hbr_mem, hbr_eq⟩ :=
          exists_nearestNeighbor (Finset.univ.image B_rel) hB_rel_ne (A_rel i)
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hbr_mem
        have hsnap_le : optDist (Finset.univ.image Bs_r) hBs_r (As_r i) ≤
            l1Dist (As_r i) (Bs_r j) :=
          optDist_le hBs_r (As_r i) (Finset.mem_image_of_mem Bs_r (Finset.mem_univ j))
        have hmul_le := mul_le_mul_of_nonneg_left hsnap_le hΔ_pos.le
        have hd_err := (abs_le.mp (hsnap_dist i j)).2
        rw [← hbr_eq]; linarith
    have hCH_err : |Δ * chamferDistIndexed As_r Bs_r hBs_r - chamferDistIndexed A B hB| ≤
        (ε / 4) * chamferDistIndexed A B hB := by
      conv_lhs => rw [← hreloc_CH]
      change |Δ * ∑ i : Fin nA, optDist (Finset.univ.image Bs_r) hBs_r (As_r i) -
          ∑ i : Fin nA, optDist (Finset.univ.image B_rel) hB_rel_ne (A_rel i)| ≤
        (ε / 4) * chamferDistIndexed A B hB
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      calc |∑ i : Fin nA, (Δ * optDist (Finset.univ.image Bs_r) hBs_r (As_r i) -
              optDist (Finset.univ.image B_rel) hB_rel_ne (A_rel i))|
          ≤ ∑ i : Fin nA, |Δ * optDist (Finset.univ.image Bs_r) hBs_r (As_r i) -
              optDist (Finset.univ.image B_rel) hB_rel_ne (A_rel i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin nA, (d : ℝ) * Δ := Finset.sum_le_sum fun i _ ↦ hopt_err i
        _ = (nA : ℝ) * ((d : ℝ) * Δ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (n : ℝ) * ((d : ℝ) * Δ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hnA) (by positivity)
        _ = ε * est / (4 * P_ratio) := by
            dsimp only [Δ]
            have hn_ne : (n : ℝ) ≠ 0 := by positivity
            have hd_ne : (d : ℝ) ≠ 0 := by positivity
            field_simp
        _ ≤ ε * (P_ratio * chamferDistIndexed A B hB) / (4 * P_ratio) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hest_hi hε0.le) (by positivity)
        _ = (ε / 4) * chamferDistIndexed A B hB := by
            have hP_ne : P_ratio ≠ 0 := by positivity
            field_simp
    refine ⟨hCH_err, fun est_int hlo hhi ↦ ?_⟩
    have ⟨hlo_ch, hhi_ch⟩ := abs_le.mp hCH_err
    have hmul_lo := mul_le_mul_of_nonneg_left hlo hΔ_pos.le
    have hmul_hi := mul_le_mul_of_nonneg_left hhi hΔ_pos.le
    have h1 : (1 - ε / 4) * (Δ * chamferDistIndexed As_r Bs_r hBs_r) ≤ Δ * est_int := by linarith
    have h2 : Δ * est_int ≤ (1 + ε / 4) * (Δ * chamferDistIndexed As_r Bs_r hBs_r) := by linarith
    constructor
    · have h3 : (1 - ε / 4) * ((1 - ε / 4) * chamferDistIndexed A B hB) ≤
          (1 - ε / 4) * (Δ * chamferDistIndexed As_r Bs_r hBs_r) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h4 : (1 - ε) * chamferDistIndexed A B hB ≤
          (1 - ε / 4) * ((1 - ε / 4) * chamferDistIndexed A B hB) := by
        have : 0 ≤ (ε / 2 + ε ^ 2 / 16) * chamferDistIndexed A B hB := by positivity
        nlinarith
      linarith
    · have h3 : (1 + ε / 4) * (Δ * chamferDistIndexed As_r Bs_r hBs_r) ≤
          (1 + ε / 4) * ((1 + ε / 4) * chamferDistIndexed A B hB) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h4 : (1 + ε / 4) * ((1 + ε / 4) * chamferDistIndexed A B hB) ≤
          (1 + ε) * chamferDistIndexed A B hB := by
        have : ε ^ 2 ≤ ε := by nlinarith
        nlinarith
      linarith
  have h1 := measureReal_mono (μ := μ) hsub
  rw [probReal_compl_eq_one_sub hBadSplit_meas] at h1
  linarith

end Papers.arxiv_2505_08957
