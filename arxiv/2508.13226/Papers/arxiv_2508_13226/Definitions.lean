module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Edelman, "Worst-case Nonparametric
   Bounds for the Student T-statistic", arXiv:2508.13226, https://arxiv.org/abs/2508.13226.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.LittlewoodOfford
public import PaperLib.Probability.Decision.OnlineRegret.MinimaxLowerBound
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Core Definitions and Elementary Tail Identities for Rademacher Sums

Core definitions and elementary properties for David Edelman's *Worst-case Nonparametric Bounds
for the Student T-statistic* (`arXiv:2508.13226v4`), proved under standard Lean axioms:

- Nonnegative unit-`L²` weight vectors (`IsUnitNonnegWeight`) and equal-weight unit nonnegative
  vectors (`IsEqualWeightVec`) in `EuclideanSpace ℝ (Fin n)`, together with coordinate support
  size (`supportCount`) and canonical `k`-sparse equal-weight vectors (`equalWeightVec`).
- Weighted Rademacher sums (`weightedRademacherSum`) and their evaluation on the Boolean
  hypercube (`cubeSum`) via `ProbabilityTheory.rademacherSign`.
- Exact mid-tail (`midTail`), strict upper tail (`strictTail`), non-strict upper tail (`geTail`),
  mid-quantile (`midQuantile`), `k`-sparse equal-weight mid-tail (`equalWeightMidTail`),
  finite-horizon equal-weight envelope (`maxEqualWeightMidTail`), and universal equal-weight
  envelope (`universalEqualWeightMidTail`).
- Counting, monotonicity, symmetry, Cauchy–Schwarz support cutoffs, and basic envelope bounds.

## Main declarations

- `Papers.«arxiv-2508.13226».IsUnitNonnegWeight`,
  `Papers.«arxiv-2508.13226».IsEqualWeightVec`,
  `Papers.«arxiv-2508.13226».supportCount`,
  `Papers.«arxiv-2508.13226».weightedRademacherSum`,
  `Papers.«arxiv-2508.13226».cubeSum`,
  `Papers.«arxiv-2508.13226».equalWeightVec`,
  `Papers.«arxiv-2508.13226».midTail`,
  `Papers.«arxiv-2508.13226».strictTail`,
  `Papers.«arxiv-2508.13226».geTail`,
  `Papers.«arxiv-2508.13226».midQuantile`,
  `Papers.«arxiv-2508.13226».equalWeightMidTail`,
  `Papers.«arxiv-2508.13226».maxEqualWeightMidTail`,
  `Papers.«arxiv-2508.13226».universalEqualWeightMidTail`.
- `Papers.«arxiv-2508.13226».midTail_eq_sum_cube`,
  `Papers.«arxiv-2508.13226».antitone_midTail`,
  `Papers.«arxiv-2508.13226».midTail_add_midTail_neg`,
  `Papers.«arxiv-2508.13226».midTail_zero`,
  `Papers.«arxiv-2508.13226».midTail_le_geTail`,
  `Papers.«arxiv-2508.13226».cubeSum_le_sqrt_supportCount_mul_norm`,
  `Papers.«arxiv-2508.13226».midTail_eq_zero_of_lt_sq`,
  `Papers.«arxiv-2508.13226».equalWeightMidTail_le_maxEqualWeightMidTail`,
  `Papers.«arxiv-2508.13226».maxEqualWeightMidTail_mono`,
  `Papers.«arxiv-2508.13226».antitone_maxEqualWeightMidTail`.

## Source correspondence

- `arXiv-2508.13226v4_WITH_FIGS.tex` (`arXiv:2508.13226v4`):
  - `\label{eq:rademacher_sum}`: `weightedRademacherSum`, `cubeSum`.
  - `\label{eq:rademacher_sum2}`: `midQuantile`.
  - `\label{eq:main_problem}`: `midTail`, `midQuantile`, `maxEqualWeightMidTail`,
    `universalEqualWeightMidTail`.
  - Section 2.1 (`M_k^{\ast}(t)`): `equalWeightVec`, `equalWeightMidTail`,
    `midTail_eq_zero_of_lt_sq`.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2508_13226

/-! ### Weight Vectors and Rademacher Sums -/

section CoreDefs

/-- Predicate expressing that `w : EuclideanSpace ℝ (Fin n)` is nonnegative in every coordinate
and has unit Euclidean norm `‖w‖ = 1`. -/
@[expose] def IsUnitNonnegWeight {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i : Fin n, 0 ≤ w i) ∧ ‖w‖ = 1

/-- Unfolding formula for `IsUnitNonnegWeight`. -/
theorem isUnitNonnegWeight_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    IsUnitNonnegWeight w ↔ (∀ i : Fin n, 0 ≤ w i) ∧ ‖w‖ = 1 := Iff.rfl

/-- Coordinatewise sum-of-squares characterization of `IsUnitNonnegWeight`. -/
@[simp, grind =]
theorem isUnitNonnegWeight_iff {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    IsUnitNonnegWeight w ↔ (∀ i : Fin n, 0 ≤ w i) ∧ ∑ i : Fin n, w i ^ 2 = 1 := by
  rw [isUnitNonnegWeight_def, EuclideanSpace.norm_eq]
  have hnn : 0 ≤ ∑ i : Fin n, ‖w i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  constructor
  · rintro ⟨hw, hnorm⟩
    refine ⟨hw, ?_⟩
    have hsq := congrArg (· ^ 2) hnorm
    rw [Real.sq_sqrt hnn, one_pow] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  · rintro ⟨hw, hsum⟩
    refine ⟨hw, ?_⟩
    have hsum' : ∑ i : Fin n, ‖w i‖ ^ 2 = 1 := by
      simpa [Real.norm_eq_abs, sq_abs] using hsum
    rw [hsum', Real.sqrt_one]

/-- In dimension `n = 0`, no weight vector can have unit Euclidean norm. -/
theorem not_isUnitNonnegWeight_zero (w : EuclideanSpace ℝ (Fin 0)) : ¬ IsUnitNonnegWeight w := by
  rw [isUnitNonnegWeight_iff]
  simp

/-- Predicate expressing that `w : EuclideanSpace ℝ (Fin n)` is a unit nonnegative weight vector
whose strictly positive coordinates are all equal. -/
@[expose] def IsEqualWeightVec {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsUnitNonnegWeight w ∧ ∀ i j : Fin n, 0 < w i → 0 < w j → w i = w j

/-- Unfolding formula for `IsEqualWeightVec`. -/
theorem isEqualWeightVec_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    IsEqualWeightVec w ↔
      IsUnitNonnegWeight w ∧ ∀ i j : Fin n, 0 < w i → 0 < w j → w i = w j := Iff.rfl

/-- Number of strictly positive coordinates `k = |{i : w_i > 0}|` of `w`. -/
noncomputable def supportCount {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) : ℕ := by
  classical exact (Finset.univ.filter (fun i : Fin n ↦ 0 < w i)).card

/-- Unfolding formula for `supportCount` (`@Finset.card`). -/
theorem supportCount_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    supportCount w = @Finset.card (Fin n)
      (@Finset.filter (Fin n) (fun i : Fin n ↦ 0 < w i) (Classical.decPred _) Finset.univ) := by
  classical rfl

/-- Any unit nonnegative weight vector has at least one strictly positive coordinate. -/
theorem supportCount_pos_of_unit {n : ℕ} {w : EuclideanSpace ℝ (Fin n)}
    (hw : IsUnitNonnegWeight w) : 0 < supportCount w := by
  classical
  rw [isUnitNonnegWeight_iff] at hw
  by_contra h0
  have hcard0 : (Finset.univ.filter (fun i : Fin n ↦ 0 < w i)).card = 0 := by
    change supportCount w = 0
    omega
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard0
  have hw0 : ∀ i : Fin n, w i = 0 := fun i ↦
    le_antisymm (not_lt.mp (by simpa using hcard0 (Finset.mem_univ i))) (hw.1 i)
  have hsum0 : ∑ i : Fin n, w i ^ 2 = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [hw0 i]
  linarith [hw.2]

/-- Weighted Rademacher sum `S(w) = ∑ i, w i * ε i` for arbitrary real variables `ε`. -/
@[expose] def weightedRademacherSum {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (ε : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, w i * ε i

/-- Unfolding formula for `weightedRademacherSum`. -/
theorem weightedRademacherSum_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (ε : Fin n → ℝ) :
    weightedRademacherSum w ε = ∑ i : Fin n, w i * ε i := rfl

/-- Evaluation of `weightedRademacherSum` on the Boolean hypercube via
`ProbabilityTheory.rademacherSign`. -/
@[expose] def cubeSum {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (b : Fin n → Bool) : ℝ :=
  weightedRademacherSum w (fun i ↦ rademacherSign (b i))

/-- Unfolding formula for `cubeSum`. -/
theorem cubeSum_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (b : Fin n → Bool) :
    cubeSum w b = ∑ i : Fin n, w i * rademacherSign (b i) := rfl

/-- Symmetric `k`-sparse equal-weight vector in `EuclideanSpace ℝ (Fin n)` with `k` active
coordinates equal to `1 / √k` and remaining coordinates `0`. -/
@[expose] noncomputable def equalWeightVec (n k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦ if (i : ℕ) < k then 1 / Real.sqrt k else 0

/-- Coordinate evaluation for `equalWeightVec`. -/
@[simp, grind =]
theorem equalWeightVec_apply (n k : ℕ) (i : Fin n) :
    equalWeightVec n k i = if (i : ℕ) < k then 1 / Real.sqrt k else 0 := rfl

private lemma filter_lt_card {n k : ℕ} (hkn : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k)).card = k := by
  have himg : Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k) =
      Finset.image (fun m : Fin k ↦ Fin.castLE hkn m) Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi
      exact ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
    · rintro ⟨m, rfl⟩
      exact m.isLt
  rw [himg, Finset.card_image_of_injective _ (fun a b h ↦ by
    ext
    simpa using congrArg Fin.val h), Finset.card_univ, Fintype.card_fin]

/-- For `1 ≤ k ≤ n`, `equalWeightVec n k` is a unit nonnegative weight vector. -/
theorem isUnitNonnegWeight_equalWeightVec {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    IsUnitNonnegWeight (equalWeightVec n k) := by
  rw [isUnitNonnegWeight_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [equalWeightVec_apply]
    split_ifs <;> positivity
  · have hsum : ∑ i : Fin n, (equalWeightVec n k i) ^ 2 =
        ∑ i : Fin n, if (i : ℕ) < k then (k : ℝ)⁻¹ else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [equalWeightVec_apply]
      split_ifs
      · rw [one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
      · simp
    rw [hsum, ← Finset.sum_filter, Finset.sum_const, filter_lt_card hkn, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]

/-- For `1 ≤ k ≤ n`, `equalWeightVec n k` is an equal-weight unit nonnegative vector. -/
theorem isEqualWeightVec_equalWeightVec {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    IsEqualWeightVec (equalWeightVec n k) := by
  refine ⟨isUnitNonnegWeight_equalWeightVec hk1 hkn, fun i j hi hj ↦ ?_⟩
  simp only [equalWeightVec_apply] at hi hj ⊢
  split_ifs at hi hj ⊢ <;> linarith

/-- The support count of `equalWeightVec n k` equals `k` for `1 ≤ k ≤ n`. -/
theorem supportCount_equalWeightVec {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    supportCount (equalWeightVec n k) = k := by
  classical
  rw [supportCount]
  have hkpos : (0 : ℝ) < 1 / Real.sqrt k := by positivity
  have hfilt : Finset.univ.filter (fun i : Fin n ↦ 0 < equalWeightVec n k i) =
      Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [equalWeightVec_apply]
    split_ifs with h
    · exact iff_of_true hkpos h
    · exact iff_of_false (lt_irrefl 0) h
  rw [hfilt, filter_lt_card hkn]

/-- Mid-tail probability `ℙ*(S(w) ≥ t) = ℙ(S(w) > t) + 1/2 * ℙ(S(w) = t)` evaluated on
`uniformBoolCubeMeasure (Fin n)`. -/
noncomputable def midTail {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  (uniformBoolCubeMeasure (Fin n)).real {b | t < cubeSum w b} +
    (1 / 2 : ℝ) * (uniformBoolCubeMeasure (Fin n)).real {b | cubeSum w b = t}

/-- Unfolding formula for `midTail`. -/
theorem midTail_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    midTail w t =
      (uniformBoolCubeMeasure (Fin n)).real {b | t < cubeSum w b} +
        (1 / 2 : ℝ) * (uniformBoolCubeMeasure (Fin n)).real {b | cubeSum w b = t} := by
  unfold midTail
  rfl

/-- Strict upper-tail probability `ℙ(S(w) > t)` on `uniformBoolCubeMeasure (Fin n)`. -/
noncomputable def strictTail {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  (uniformBoolCubeMeasure (Fin n)).real {b | t < cubeSum w b}

/-- Unfolding formula for `strictTail`. -/
theorem strictTail_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    strictTail w t = (uniformBoolCubeMeasure (Fin n)).real {b | t < cubeSum w b} := by
  unfold strictTail
  rfl

/-- Non-strict upper-tail probability `ℙ(S(w) ≥ t)` on `uniformBoolCubeMeasure (Fin n)`. -/
noncomputable def geTail {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  (uniformBoolCubeMeasure (Fin n)).real {b | t ≤ cubeSum w b}

/-- Unfolding formula for `geTail`. -/
theorem geTail_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    geTail w t = (uniformBoolCubeMeasure (Fin n)).real {b | t ≤ cubeSum w b} := by
  unfold geTail
  rfl

/-- Mid-quantile `Q̃(S(w); α) = sSup {t : ℝ | α ≤ midTail w t}`. -/
noncomputable def midQuantile {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (α : ℝ) : ℝ :=
  sSup {t : ℝ | α ≤ midTail w t}

/-- Unfolding formula for `midQuantile`. -/
theorem midQuantile_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    midQuantile w α = sSup {t : ℝ | α ≤ midTail w t} := by
  unfold midQuantile
  rfl

/-- Explicit `k`-sparse equal-weight mid-tail probability `M_k*(t)`. -/
@[expose] noncomputable def equalWeightMidTail (k : ℕ) (t : ℝ) : ℝ :=
  midTail (equalWeightVec k k) t

/-- Unfolding formula for `equalWeightMidTail`. -/
theorem equalWeightMidTail_def (k : ℕ) (t : ℝ) :
    equalWeightMidTail k t = midTail (equalWeightVec k k) t := rfl

/-- Finite-search equal-weight envelope `M_n*(t) = sup_{1 ≤ k ≤ n} M_k*(t)`. -/
noncomputable def maxEqualWeightMidTail (n : ℕ) (t : ℝ) : ℝ :=
  if h : 1 ≤ n then
    (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr h) (fun k ↦ equalWeightMidTail k t)
  else 0

/-- Unfolding formula for `maxEqualWeightMidTail`. -/
theorem maxEqualWeightMidTail_def (n : ℕ) (t : ℝ) :
    maxEqualWeightMidTail n t =
      if h : 1 ≤ n then
        (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr h) (fun k ↦ equalWeightMidTail k t)
      else 0 := by
  unfold maxEqualWeightMidTail
  rfl

/-- Universal equal-weight upper envelope `sup_{n : ℕ} M_n*(t)`. -/
noncomputable def universalEqualWeightMidTail (t : ℝ) : ℝ :=
  ⨆ n : ℕ, maxEqualWeightMidTail n t

/-- Unfolding formula for `universalEqualWeightMidTail`. -/
theorem universalEqualWeightMidTail_def (t : ℝ) :
    universalEqualWeightMidTail t = ⨆ n : ℕ, maxEqualWeightMidTail n t := by
  unfold universalEqualWeightMidTail
  rfl

end CoreDefs

/-! ### Counting, Tails, Symmetry, and Envelope Monotonicity -/

section TailIdentities

/-- Under `uniformBoolCubeMeasure (Fin n)`, `midTail` equals the finite-sum count of hypercube
vertices weighted by `2` for strict exceedance and `1` for equality, divided by `2^(n+1)`. -/
theorem midTail_eq_sum_cube {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    midTail w t =
      (2 * ((Finset.univ.filter (fun b : Fin n → Bool ↦ t < cubeSum w b)).card : ℝ) +
          ((Finset.univ.filter (fun b : Fin n → Bool ↦ cubeSum w b = t)).card : ℝ)) /
        (2 : ℝ) ^ (n + 1) := by
  classical
  rw [midTail_def, uniformBoolCubeMeasure_real_apply, uniformBoolCubeMeasure_real_apply]
  have h1 : {b : Fin n → Bool | t < cubeSum w b}.ncard =
      (Finset.univ.filter (fun b : Fin n → Bool ↦ t < cubeSum w b)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext b
    simp
  have h2 : {b : Fin n → Bool | cubeSum w b = t}.ncard =
      (Finset.univ.filter (fun b : Fin n → Bool ↦ cubeSum w b = t)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext b
    simp
  rw [h1, h2, Fintype.card_fin, pow_succ]
  ring

/-- `midTail` is nonnegative. -/
theorem midTail_nonneg {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (t : ℝ) : 0 ≤ midTail w t := by
  rw [midTail_eq_sum_cube]
  positivity

/-- `midTail` is at most `1`. -/
theorem midTail_le_one {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (t : ℝ) : midTail w t ≤ 1 := by
  classical
  rw [midTail_eq_sum_cube, pow_succ]
  have hdisj : Disjoint (Finset.univ.filter (fun b : Fin n → Bool ↦ t < cubeSum w b))
      (Finset.univ.filter (fun b : Fin n → Bool ↦ cubeSum w b = t)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith
  have hcard : (Finset.univ.filter (fun b : Fin n → Bool ↦ t < cubeSum w b)).card +
      (Finset.univ.filter (fun b : Fin n → Bool ↦ cubeSum w b = t)).card ≤ 2 ^ n := by
    rw [← Finset.card_union_of_disjoint hdisj]
    calc (Finset.univ.filter (fun b : Fin n → Bool ↦ t < cubeSum w b) ∪
            Finset.univ.filter (fun b : Fin n → Bool ↦ cubeSum w b = t)).card
        ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_le_univ _
      _ = 2 ^ n := by simp [Fintype.card_bool, Fintype.card_fin]
  have hcardR :
      ((Finset.univ.filter (fun b : Fin n → Bool ↦ t < cubeSum w b)).card : ℝ) +
      ((Finset.univ.filter (fun b : Fin n → Bool ↦ cubeSum w b = t)).card : ℝ) ≤
        (2 : ℝ) ^ n := by
    exact_mod_cast hcard
  have hden : (0 : ℝ) < (2 : ℝ) ^ n * 2 := by positivity
  rw [div_le_one hden]
  linarith

/-- `midTail` is antitone in the threshold `t`. -/
theorem antitone_midTail {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) : Antitone (midTail w) := by
  intro t₁ t₂ hle
  rw [midTail_def, midTail_def]
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rfl
  · have hsub : {b : Fin n → Bool | t₂ < cubeSum w b} ∪ {b | cubeSum w b = t₂} ⊆
        {b | t₁ < cubeSum w b} := by
      intro b hb
      rcases hb with hgt | heq2
      · exact hlt.trans hgt
      · change cubeSum w b = t₂ at heq2
        change t₁ < cubeSum w b
        rw [heq2]
        exact hlt
    have hdisj : Disjoint {b : Fin n → Bool | t₂ < cubeSum w b} {b | cubeSum w b = t₂} := by
      rw [Set.disjoint_iff]
      intro b ⟨h1, h2⟩
      change t₂ < cubeSum w b at h1
      change cubeSum w b = t₂ at h2
      linarith
    have hunion :
        (uniformBoolCubeMeasure (Fin n)).real
            ({b | t₂ < cubeSum w b} ∪ {b | cubeSum w b = t₂}) =
          (uniformBoolCubeMeasure (Fin n)).real {b | t₂ < cubeSum w b} +
            (uniformBoolCubeMeasure (Fin n)).real {b | cubeSum w b = t₂} :=
      measureReal_union hdisj (.of_discrete)
    have hle1 :
        (uniformBoolCubeMeasure (Fin n)).real {b | t₂ < cubeSum w b} +
          (1 / 2 : ℝ) * (uniformBoolCubeMeasure (Fin n)).real {b | cubeSum w b = t₂} ≤
          (uniformBoolCubeMeasure (Fin n)).real
            ({b | t₂ < cubeSum w b} ∪ {b | cubeSum w b = t₂}) := by
      rw [hunion]
      linarith [measureReal_nonneg (μ := uniformBoolCubeMeasure (Fin n))
        (s := {b : Fin n → Bool | cubeSum w b = t₂})]
    have hle2 :
        (uniformBoolCubeMeasure (Fin n)).real
            ({b | t₂ < cubeSum w b} ∪ {b | cubeSum w b = t₂}) ≤
          (uniformBoolCubeMeasure (Fin n)).real {b | t₁ < cubeSum w b} :=
      measureReal_mono hsub
    have hnn : 0 ≤ (1 / 2 : ℝ) *
        (uniformBoolCubeMeasure (Fin n)).real {b | cubeSum w b = t₁} := by
      positivity
    linarith

/-- Ordering sandwich `strictTail w t ≤ midTail w t`. -/
theorem strictTail_le_midTail {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    strictTail w t ≤ midTail w t := by
  rw [strictTail_def, midTail_def]
  have hnn : 0 ≤ (1 / 2 : ℝ) * (uniformBoolCubeMeasure (Fin n)).real {b | cubeSum w b = t} := by
    positivity
  linarith

/-- Non-strict upper bound `midTail w t ≤ geTail w t`. -/
theorem midTail_le_geTail {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    midTail w t ≤ geTail w t := by
  rw [midTail_def, geTail_def]
  have hdisj : Disjoint {b : Fin n → Bool | t < cubeSum w b} {b | cubeSum w b = t} := by
    rw [Set.disjoint_iff]
    intro b ⟨h1, h2⟩
    change t < cubeSum w b at h1
    change cubeSum w b = t at h2
    linarith
  have hunion : {b : Fin n → Bool | t ≤ cubeSum w b} =
      {b | t < cubeSum w b} ∪ {b | cubeSum w b = t} := by
    ext b
    simp [le_iff_lt_or_eq, eq_comm]
  rw [hunion, measureReal_union hdisj (.of_discrete)]
  linarith [measureReal_nonneg (μ := uniformBoolCubeMeasure (Fin n))
    (s := {b : Fin n → Bool | cubeSum w b = t})]

/-- Symmetry of the Boolean hypercube flips `cubeSum w (! ·) = - cubeSum w ·`. -/
theorem cubeSum_neg {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (b : Fin n → Bool) :
    cubeSum w (fun i ↦ !b i) = -cubeSum w b := by
  simp only [cubeSum_def, rademacherSign_not, mul_neg, Finset.sum_neg_distrib]

/-- Symmetry identity `midTail w t + midTail w (-t) = 1`. -/
theorem midTail_add_midTail_neg {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    midTail w t + midTail w (-t) = 1 := by
  classical
  let flip : Equiv.Perm (Fin n → Bool) :=
    { toFun := fun b i ↦ !b i
      invFun := fun b i ↦ !b i
      left_inv := fun b ↦ by ext i; simp
      right_inv := fun b ↦ by ext i; simp }
  have hneg_lt : (Finset.univ.filter (fun b : Fin n → Bool ↦ -t < cubeSum w b)).card =
      (Finset.univ.filter (fun b : Fin n → Bool ↦ cubeSum w b < t)).card := by
    refine Finset.card_bij (fun b _ ↦ flip b) (fun b hb ↦ ?_)
      (fun a _ b _ h ↦ flip.injective h) (fun b hb ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      change -t < cubeSum w b at hb
      change cubeSum w (fun i ↦ !b i) < t
      rw [cubeSum_neg]; linarith
    · refine ⟨flip b, ?_, flip.left_inv b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      change cubeSum w b < t at hb
      change -t < cubeSum w (fun i ↦ !b i)
      rw [cubeSum_neg]; linarith
  have hneg_eq : (Finset.univ.filter (fun b : Fin n → Bool ↦ cubeSum w b = -t)).card =
      (Finset.univ.filter (fun b : Fin n → Bool ↦ cubeSum w b = t)).card := by
    refine Finset.card_bij (fun b _ ↦ flip b) (fun b hb ↦ ?_)
      (fun a _ b _ h ↦ flip.injective h) (fun b hb ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      change cubeSum w b = -t at hb
      change cubeSum w (fun i ↦ !b i) = t
      rw [cubeSum_neg]; linarith
    · refine ⟨flip b, ?_, flip.left_inv b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      change cubeSum w b = t at hb
      change cubeSum w (fun i ↦ !b i) = -t
      rw [cubeSum_neg]; linarith
  rw [midTail_eq_sum_cube, midTail_eq_sum_cube, hneg_lt, hneg_eq]
  have hpart1 : (Finset.univ.filter (fun b : Fin n → Bool ↦ t < cubeSum w b)).card +
      (Finset.univ.filter (fun b : Fin n → Bool ↦ cubeSum w b = t)).card +
      (Finset.univ.filter (fun b : Fin n → Bool ↦ cubeSum w b < t)).card = 2 ^ n := by
    have hdisj1 : Disjoint (Finset.univ.filter (fun b : Fin n → Bool ↦ t < cubeSum w b))
        (Finset.univ.filter (fun b : Fin n → Bool ↦ cubeSum w b = t)) :=
      Finset.disjoint_filter.mpr fun b _ h1 h2 ↦ by linarith
    have hdisj2 : Disjoint (Finset.univ.filter (fun b : Fin n → Bool ↦ t < cubeSum w b) ∪
        Finset.univ.filter (fun b : Fin n → Bool ↦ cubeSum w b = t))
        (Finset.univ.filter (fun b : Fin n → Bool ↦ cubeSum w b < t)) :=
      Finset.disjoint_left.mpr fun b hb1 hb2 ↦ by
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hb1 hb2
        rcases hb1 with h | h <;> linarith
    have huniv : Finset.univ.filter (fun b : Fin n → Bool ↦ t < cubeSum w b) ∪
        Finset.univ.filter (fun b : Fin n → Bool ↦ cubeSum w b = t) ∪
        Finset.univ.filter (fun b : Fin n → Bool ↦ cubeSum w b < t) = Finset.univ := by
      ext b
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases lt_trichotomy t (cubeSum w b) with h1 | h2 | h3
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2.symm)
      · exact Or.inr h3
    rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2, huniv,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hpartR :
      ((Finset.univ.filter (fun b : Fin n → Bool ↦ t < cubeSum w b)).card : ℝ) +
      ((Finset.univ.filter (fun b : Fin n → Bool ↦ cubeSum w b = t)).card : ℝ) +
      ((Finset.univ.filter (fun b : Fin n → Bool ↦ cubeSum w b < t)).card : ℝ) = (2 : ℝ) ^ n := by
    exact_mod_cast hpart1
  rw [pow_succ]
  have hne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  field_simp [hne]
  linarith

/-- At the origin `t = 0`, `midTail w 0 = 1/2` for any weight vector. -/
@[simp, grind =]
theorem midTail_zero {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) : midTail w 0 = 1 / 2 := by
  have h := midTail_add_midTail_neg w 0
  rw [neg_zero] at h
  linarith

/-- For `t ≥ 0`, `midTail w t ≤ 1/2`. -/
theorem midTail_le_half {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    midTail w t ≤ 1 / 2 := by
  simpa [midTail_zero] using antitone_midTail w ht

/-- Upper bound `cubeSum w b ≤ ∑ i, |w i|`. -/
theorem cubeSum_le_sum_abs {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (b : Fin n → Bool) :
    cubeSum w b ≤ ∑ i : Fin n, |w i| := by
  rw [cubeSum_def]
  calc ∑ i : Fin n, w i * rademacherSign (b i)
      ≤ |∑ i : Fin n, w i * rademacherSign (b i)| := le_abs_self _
    _ ≤ ∑ i : Fin n, |w i * rademacherSign (b i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin n, |w i| :=
        Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_rademacherSign, mul_one]

/-- Cauchy–Schwarz support bound: `cubeSum w b ≤ √(supportCount w) * ‖w‖`. -/
theorem cubeSum_le_sqrt_supportCount_mul_norm {n : ℕ} (w : EuclideanSpace ℝ (Fin n))
    (hw : ∀ i : Fin n, 0 ≤ w i) (b : Fin n → Bool) :
    cubeSum w b ≤ Real.sqrt (supportCount w) * ‖w‖ := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ 0 < w i)
  have hsupp_sum : ∑ i : Fin n, |w i| = ∑ i ∈ s, w i * 1 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ 0 < w i)]
    have hz : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ 0 < w i), |w i| = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hle := not_lt.mp (Finset.mem_filter.mp hi).2
      have h0 : w i = 0 := le_antisymm hle (hw i)
      simp [h0]
    rw [hz, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [abs_of_nonneg (hw i), mul_one]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt s (fun i ↦ w i) (fun _ ↦ 1)
  have hnorm_sq : ∑ i ∈ s, w i ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    calc ∑ i ∈ s, w i ^ 2
        ≤ ∑ i : Fin n, w i ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ ↦ sq_nonneg _)
      _ = ∑ i : Fin n, ‖w i‖ ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
            rw [Real.norm_eq_abs, sq_abs]
  have hsqrt_le : Real.sqrt (∑ i ∈ s, w i ^ 2) ≤ ‖w‖ :=
    (Real.sqrt_le_sqrt hnorm_sq).trans_eq (Real.sqrt_sq (norm_nonneg w))
  have hcard : ∑ _i ∈ s, (1 : ℝ) ^ 2 = (supportCount w : ℝ) := by
    simp [supportCount, s]
  rw [hcard] at hcs
  calc cubeSum w b ≤ ∑ i : Fin n, |w i| := cubeSum_le_sum_abs w b
    _ = ∑ i ∈ s, w i * 1 := hsupp_sum
    _ ≤ Real.sqrt (∑ i ∈ s, w i ^ 2) * Real.sqrt (supportCount w) := hcs
    _ ≤ ‖w‖ * Real.sqrt (supportCount w) :=
        mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _)
    _ = Real.sqrt (supportCount w) * ‖w‖ := mul_comm _ _

/-- `k`-sparse equal-weight sum bounded by `√k`. -/
theorem cubeSum_equalWeightVec_le_sqrt (k : ℕ) (b : Fin k → Bool) :
    cubeSum (equalWeightVec k k) b ≤ Real.sqrt k := by
  by_cases hk : k = 0
  · subst hk; simp [cubeSum_def]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    have hwt := isUnitNonnegWeight_equalWeightVec hk1 le_rfl
    have h := cubeSum_le_sqrt_supportCount_mul_norm (equalWeightVec k k) hwt.1 b
    rwa [supportCount_equalWeightVec hk1 le_rfl, hwt.2, mul_one] at h

/-- If `k < t ^ 2` with `0 < t`, then `equalWeightMidTail k t = 0`. -/
theorem midTail_eq_zero_of_lt_sq {k : ℕ} {t : ℝ} (ht : 0 < t) (hkt : (k : ℝ) < t ^ 2) :
    equalWeightMidTail k t = 0 := by
  rw [equalWeightMidTail_def, midTail_eq_sum_cube]
  have hlt : ∀ b : Fin k → Bool, cubeSum (equalWeightVec k k) b < t := by
    intro b
    have hle := cubeSum_equalWeightVec_le_sqrt k b
    have hsqrt : Real.sqrt k < t := Real.sqrt_lt' ht |>.mpr hkt
    exact hle.trans_lt hsqrt
  have h1 :
      Finset.univ.filter (fun b : Fin k → Bool ↦ t < cubeSum (equalWeightVec k k) b) = ∅ := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_lt]
    exact (hlt b).le
  have h2 :
      Finset.univ.filter (fun b : Fin k → Bool ↦ cubeSum (equalWeightVec k k) b = t) = ∅ := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact (hlt b).ne
  simp [h1, h2]

/-- `equalWeightMidTail 0 t` equals `1` for `t < 0`, `1/2` at `t = 0`, and `0` for `t > 0`. -/
theorem equalWeightMidTail_zero (t : ℝ) :
    equalWeightMidTail 0 t = if t < 0 then 1 else if t = 0 then 1 / 2 else 0 := by
  rw [equalWeightMidTail_def, midTail_eq_sum_cube]
  have hsum : ∀ b : Fin 0 → Bool, cubeSum (equalWeightVec 0 0) b = 0 := fun b ↦ by
    simp [cubeSum_def]
  split_ifs with hlt heq
  · have h1 : Finset.univ.filter (fun b : Fin 0 → Bool ↦ t < cubeSum (equalWeightVec 0 0) b) =
        Finset.univ := by ext b; simp [hsum b, hlt]
    have h2 : Finset.univ.filter (fun b : Fin 0 → Bool ↦ cubeSum (equalWeightVec 0 0) b = t) =
        ∅ := by ext b; simp [hsum b, hlt.ne']
    rw [h1, h2]
    simp
  · have h1 : Finset.univ.filter (fun b : Fin 0 → Bool ↦ t < cubeSum (equalWeightVec 0 0) b) =
        ∅ := by ext b; simp [hsum b, heq]
    have h2 : Finset.univ.filter (fun b : Fin 0 → Bool ↦ cubeSum (equalWeightVec 0 0) b = t) =
        Finset.univ := by ext b; simp [hsum b, heq]
    rw [h1, h2]
    simp
  · have hgt : 0 < t := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
    have h1 : Finset.univ.filter (fun b : Fin 0 → Bool ↦ t < cubeSum (equalWeightVec 0 0) b) =
        ∅ := by ext b; simp [hsum b, hgt.le]
    have h2 : Finset.univ.filter (fun b : Fin 0 → Bool ↦ cubeSum (equalWeightVec 0 0) b = t) =
        ∅ := by
      ext b
      simp [hsum b, hgt.ne]
    rw [h1, h2]
    simp

/-- `equalWeightMidTail k t ≤ maxEqualWeightMidTail n t` for any `1 ≤ k ≤ n`. -/
theorem equalWeightMidTail_le_maxEqualWeightMidTail {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (t : ℝ) :
    equalWeightMidTail k t ≤ maxEqualWeightMidTail n t := by
  have hn : 1 ≤ n := hk.trans hkn
  rw [maxEqualWeightMidTail_def]
  split_ifs
  exact Finset.le_sup' (fun j ↦ equalWeightMidTail j t) (Finset.mem_Icc.mpr ⟨hk, hkn⟩)

/-- `maxEqualWeightMidTail n t` is monotone in `n` for `1 ≤ m ≤ n`. -/
theorem maxEqualWeightMidTail_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (t : ℝ) :
    maxEqualWeightMidTail m t ≤ maxEqualWeightMidTail n t := by
  rw [maxEqualWeightMidTail_def]
  split_ifs
  refine Finset.sup'_le (Finset.nonempty_Icc.mpr hm) _ fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  exact equalWeightMidTail_le_maxEqualWeightMidTail hk.1 (hk.2.trans hmn) t

/-- `maxEqualWeightMidTail n t` is antitone in the threshold `t`. -/
theorem antitone_maxEqualWeightMidTail (n : ℕ) : Antitone (maxEqualWeightMidTail n) := by
  intro t₁ t₂ hle
  by_cases hn : 1 ≤ n
  · rw [maxEqualWeightMidTail_def, maxEqualWeightMidTail_def]
    split_ifs
    refine Finset.sup'_le (Finset.nonempty_Icc.mpr hn) _ fun k hk ↦ ?_
    refine (antitone_midTail (equalWeightVec k k) hle).trans ?_
    exact Finset.le_sup' (fun j ↦ equalWeightMidTail j t₁) hk
  · simp [maxEqualWeightMidTail_def, hn]

end TailIdentities

end Papers.arxiv_2508_13226
