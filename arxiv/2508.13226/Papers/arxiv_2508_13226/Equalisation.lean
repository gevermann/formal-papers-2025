module

public import Papers.arxiv_2508_13226.TailBounds

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Multiset.Sort

/-!
# Equalisation Lemma, Bias Counterexample, and Small-Dimension Maximisers

Formalization of Section 2 (`\label{thm:main}`, `\label{lem:equalisation}`) of David Edelman's
*Worst-case Nonparametric Bounds for the Student T-statistic* (`arXiv:2508.13226v4`), proved under
standard Lean axioms:

- Two-coordinate norm-preserving plane rotations `rotateWeight w i j θ` preserving unit Euclidean
  norm and keeping coordinates nonnegative for small `|θ|` when `0 < w j < w i`.
- Exact sign-fiber `signFiber w x` and upper median `upperMedian s` on finite real multisets,
  together with the deterministic order-statistic strict-increase criterion
  `lt_upperMedian_of_majority_gt` (and its sharp half-ceil form `lt_upperMedian_of_half_le_gt`).
- Derivative identity `hasDerivAt_cubeSum_rotateWeight_zero` (`\eqref{eq:slope}`), the
  **Equalisation Lemma** (`equalisation_lemma`, `\label{lem:equalisation}`), its local-maximiser
  corollaries (`no_unequal_nonzero_of_local_max_fiber_upperMedian`,
  `isEqualWeightVec_of_local_max_fiber_upperMedian`), and the non-degenerate `Fin 2`
  local-maximiser witness `exists_local_max_fiber_upperMedian_witness`, proved directly via the
  two-coordinate linear-vs-quadratic Taylor expansion without relying on the flawed intermediate
  conditional-bias step `\eqref{eq:bias}`.
- Counterexample witness `bias_inequality_counterexample` refuting `\eqref{eq:bias}`
  (`\PP(\varepsilon_j = +1 \mid S = x) > 1/2`) on `n = 2`, `w = (4/5, 3/5)` at `x = 1/5` (with
  positive event probability `1/4`).
- Unconditional proofs of Theorem 1 (`\label{thm:main}`) in dimensions `n = 1` (`thm_main_dim1`) and
  `n = 2` (`thm_main_dim2`).

## Main declarations

- `Papers.«arxiv-2508.13226».rotateWeight`, `Papers.«arxiv-2508.13226».rotateWeight_def`,
  `Papers.«arxiv-2508.13226».rotateWeight_apply_left`,
  `Papers.«arxiv-2508.13226».rotateWeight_apply_right`,
  `Papers.«arxiv-2508.13226».rotateWeight_apply_of_ne`,
  `Papers.«arxiv-2508.13226».rotateWeight_zero`,
  `Papers.«arxiv-2508.13226».norm_rotateWeight_eq`,
  `Papers.«arxiv-2508.13226».norm_rotateWeight_sub_le`,
  `Papers.«arxiv-2508.13226».isUnitNonnegWeight_rotateWeight_of_lt`.
- `Papers.«arxiv-2508.13226».signFiber`, `Papers.«arxiv-2508.13226».signFiber_def`,
  `Papers.«arxiv-2508.13226».mem_signFiber`,
  `Papers.«arxiv-2508.13226».upperMedian`, `Papers.«arxiv-2508.13226».upperMedian_of_ne_zero`,
  `Papers.«arxiv-2508.13226».upperMedian_zero`,
  `Papers.«arxiv-2508.13226».upperMedian_eq_const_of_forall_eq`,
  `Papers.«arxiv-2508.13226».lt_upperMedian_of_half_le_gt`,
  `Papers.«arxiv-2508.13226».lt_upperMedian_of_majority_gt`.
- `Papers.«arxiv-2508.13226».cubeSum_rotateWeight_sub`,
  `Papers.«arxiv-2508.13226».hasDerivAt_cubeSum_rotateWeight_zero`,
  `Papers.«arxiv-2508.13226».equalisation_lemma`,
  `Papers.«arxiv-2508.13226».no_unequal_nonzero_of_local_max_fiber_upperMedian`,
  `Papers.«arxiv-2508.13226».isEqualWeightVec_of_local_max_fiber_upperMedian`,
  `Papers.«arxiv-2508.13226».exists_local_max_fiber_upperMedian_witness`,
  `Papers.«arxiv-2508.13226».bias_inequality_counterexample`.
- `Papers.«arxiv-2508.13226».thm_main_dim1`, `Papers.«arxiv-2508.13226».thm_main_dim2`.

## Source correspondence

- `arXiv-2508.13226v4_WITH_FIGS.tex` (`arXiv:2508.13226v4`):
  - `\label{thm:main}`: `thm_main_dim1`, `thm_main_dim2`.
  - `\label{lem:equalisation}`: `rotateWeight`, `signFiber`, `upperMedian`, `equalisation_lemma`,
    `no_unequal_nonzero_of_local_max_fiber_upperMedian`,
    `isEqualWeightVec_of_local_max_fiber_upperMedian`.
  - `\eqref{eq:slope}`: `hasDerivAt_cubeSum_rotateWeight_zero`.
  - `\eqref{eq:bias}`: `bias_inequality_counterexample`.
-/

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Edelman, "Worst-case Nonparametric
   Bounds for the Student T-statistic", arXiv:2508.13226, https://arxiv.org/abs/2508.13226.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2508_13226

/-! ### Two-Coordinate Norm-Preserving Rotations -/

section PlaneRotation

/-- Plane rotation of `w : EuclideanSpace ℝ (Fin n)` by angle `θ` in the `(i, j)`-coordinates:
`w_i(θ) = w_i cos θ + w_j sin θ`, `w_j(θ) = w_j cos θ - w_i sin θ`, and `w_k(θ) = w_k` for
`k ≠ i, j`. -/
@[expose] noncomputable def rotateWeight {n : ℕ} (w : EuclideanSpace ℝ (Fin n))
    (i j : Fin n) (θ : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm fun k ↦
    if k = i then w i * Real.cos θ + w j * Real.sin θ
    else if k = j then w j * Real.cos θ - w i * Real.sin θ
    else w k

/-- Unfolding formula for `rotateWeight`. -/
theorem rotateWeight_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (i j : Fin n) (θ : ℝ) :
    rotateWeight w i j θ =
      (WithLp.equiv 2 (Fin n → ℝ)).symm fun k ↦
        if k = i then w i * Real.cos θ + w j * Real.sin θ
        else if k = j then w j * Real.cos θ - w i * Real.sin θ
        else w k := rfl

/-- Evaluation of `rotateWeight w i j θ` at coordinate `i`. -/
@[simp, grind =]
theorem rotateWeight_apply_left {n : ℕ} (w : EuclideanSpace ℝ (Fin n))
    (i j : Fin n) (θ : ℝ) :
    rotateWeight w i j θ i = w i * Real.cos θ + w j * Real.sin θ := by
  simp [rotateWeight_def]

/-- Evaluation of `rotateWeight w i j θ` at coordinate `j` when `i ≠ j`. -/
@[simp, grind =]
theorem rotateWeight_apply_right {n : ℕ} (w : EuclideanSpace ℝ (Fin n))
    {i j : Fin n} (hij : i ≠ j) (θ : ℝ) :
    rotateWeight w i j θ j = w j * Real.cos θ - w i * Real.sin θ := by
  simp [rotateWeight_def, hij.symm]

/-- Evaluation of `rotateWeight w i j θ` at any coordinate `k ∉ {i, j}`. -/
@[simp, grind =]
theorem rotateWeight_apply_of_ne {n : ℕ} (w : EuclideanSpace ℝ (Fin n))
    {i j k : Fin n} (hki : k ≠ i) (hkj : k ≠ j) (θ : ℝ) :
    rotateWeight w i j θ k = w k := by
  simp [rotateWeight_def, hki, hkj]

/-- Rotating by angle `0` leaves `w` unchanged. -/
@[simp, grind =]
theorem rotateWeight_zero {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    rotateWeight w i j 0 = w := by
  ext k
  by_cases hki : k = i
  · subst hki; simp
  · by_cases hkj : k = j
    · subst hkj; simp [rotateWeight_apply_right w (Ne.symm hki)]
    · simp [rotateWeight_apply_of_ne w hki hkj]

/-- A two-coordinate plane rotation (`i ≠ j`) preserves Euclidean norm:
`‖rotateWeight w i j θ‖ = ‖w‖`. -/
theorem norm_rotateWeight_eq {n : ℕ} (w : EuclideanSpace ℝ (Fin n))
    {i j : Fin n} (hij : i ≠ j) (θ : ℝ) :
    ‖rotateWeight w i j θ‖ = ‖w‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  have hsq : ∀ v : EuclideanSpace ℝ (Fin n),
      ∑ k : Fin n, ‖v k‖ ^ 2 = ∑ k : Fin n, (v k) ^ 2 := fun v ↦
    Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  rw [hsq, hsq]
  have hsplit : ∀ f : Fin n → ℝ,
      ∑ k : Fin n, f k =
        f i + (f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k) := by
    intro f
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)]
    congr 1
    exact (Finset.add_sum_erase (Finset.univ.erase i) f
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)).symm
  rw [hsplit (fun k ↦ (rotateWeight w i j θ k) ^ 2), hsplit (fun k ↦ (w k) ^ 2)]
  have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, (rotateWeight w i j θ k) ^ 2 =
      ∑ k ∈ (Finset.univ.erase i).erase j, (w k) ^ 2 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [rotateWeight_apply_of_ne w hki hkj θ]
  rw [hrest, rotateWeight_apply_left, rotateWeight_apply_right w hij]
  have htrig : (w i * Real.cos θ + w j * Real.sin θ) ^ 2 +
      (w j * Real.cos θ - w i * Real.sin θ) ^ 2 = w i ^ 2 + w j ^ 2 := by
    calc (w i * Real.cos θ + w j * Real.sin θ) ^ 2 +
          (w j * Real.cos θ - w i * Real.sin θ) ^ 2
        = (w i ^ 2 + w j ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = w i ^ 2 + w j ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  linarith

/-- Euclidean displacement bound `‖rotateWeight w i j θ - w‖ ≤ |θ|` for any unit vector `w`. -/
theorem norm_rotateWeight_sub_le {n : ℕ} {w : EuclideanSpace ℝ (Fin n)} (hw : ‖w‖ = 1)
    {i j : Fin n} (hij : i ≠ j) (θ : ℝ) :
    ‖rotateWeight w i j θ - w‖ ≤ |θ| := by
  have hsq_le : ‖rotateWeight w i j θ - w‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hsq : ∑ k : Fin n, ‖(rotateWeight w i j θ - w) k‖ ^ 2 =
        ∑ k : Fin n, ((rotateWeight w i j θ - w) k) ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [hsq]
    have hsplit : ∀ f : Fin n → ℝ,
        ∑ k : Fin n, f k =
          f i + (f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k) := by
      intro f
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)]
      congr 1
      exact (Finset.add_sum_erase (Finset.univ.erase i) f
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)).symm
    rw [hsplit (fun k ↦ ((rotateWeight w i j θ - w) k) ^ 2)]
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, ((rotateWeight w i j θ - w) k) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [PiLp.sub_apply, rotateWeight_apply_of_ne w hki hkj θ]
    rw [hrest, add_zero]
    have hdi : (rotateWeight w i j θ - w) i = w i * (Real.cos θ - 1) + w j * Real.sin θ := by
      simp [PiLp.sub_apply, rotateWeight_apply_left]; ring
    have hdj : (rotateWeight w i j θ - w) j = w j * (Real.cos θ - 1) - w i * Real.sin θ := by
      simp [PiLp.sub_apply, rotateWeight_apply_right w hij]; ring
    rw [hdi, hdj]
    have halg : (w i * (Real.cos θ - 1) + w j * Real.sin θ) ^ 2 +
        (w j * (Real.cos θ - 1) - w i * Real.sin θ) ^ 2 =
        (w i ^ 2 + w j ^ 2) * (2 - 2 * Real.cos θ) := by
      calc (w i * (Real.cos θ - 1) + w j * Real.sin θ) ^ 2 +
            (w j * (Real.cos θ - 1) - w i * Real.sin θ) ^ 2
          = (w i ^ 2 + w j ^ 2) * ((Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2) := by ring
        _ = (w i ^ 2 + w j ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2 + 1 - 2 * Real.cos θ) := by ring
        _ = (w i ^ 2 + w j ^ 2) * (2 - 2 * Real.cos θ) := by rw [Real.sin_sq_add_cos_sq]; ring
    have hwij_le : w i ^ 2 + w j ^ 2 ≤ 1 := by
      have hnorm_sq : ∑ k : Fin n, (w k) ^ 2 = 1 := by
        have h1 := congrArg (· ^ 2) hw
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          one_pow] at h1
        simpa [Real.norm_eq_abs, sq_abs] using h1
      rw [← hnorm_sq, hsplit (fun k ↦ (w k) ^ 2)]
      have hnonneg : 0 ≤ ∑ k ∈ (Finset.univ.erase i).erase j, (w k) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    have hcos_bd : 2 - 2 * Real.cos θ ≤ |θ| ^ 2 := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := θ)
      rw [sq_abs]
      linarith
    have h2cos_nn : 0 ≤ 2 - 2 * Real.cos θ := by linarith [Real.cos_le_one θ]
    rw [halg]
    nlinarith [sq_nonneg (w i), sq_nonneg (w j)]
  nlinarith [norm_nonneg (rotateWeight w i j θ - w), abs_nonneg θ]

/-- If `IsUnitNonnegWeight w` and `0 < w j < w i` (`i ≠ j`), then for all sufficiently small `|θ|`,
`rotateWeight w i j θ` remains a unit nonnegative weight vector. -/
theorem isUnitNonnegWeight_rotateWeight_of_lt {n : ℕ} {w : EuclideanSpace ℝ (Fin n)}
    (hw : IsUnitNonnegWeight w) {i j : Fin n} (hij : i ≠ j)
    (hwj_pos : 0 < w j) (hwji : w j < w i) :
    ∃ δ > 0, ∀ θ : ℝ, |θ| < δ → IsUnitNonnegWeight (rotateWeight w i j θ) := by
  have hwi_pos : 0 < w i := hwj_pos.trans hwji
  refine ⟨min (1 / 2) (w j / (2 * w i)), lt_min (by norm_num) (by positivity), fun θ hθ ↦ ?_⟩
  have hθ_half : |θ| < 1 / 2 := lt_of_lt_of_le hθ (min_le_left _ _)
  have hθ_rat : |θ| < w j / (2 * w i) := lt_of_lt_of_le hθ (min_le_right _ _)
  have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos θ := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := θ)
    have h2 : θ ^ 2 ≤ 1 / 4 := by
      have : |θ| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [abs_nonneg θ]
      rw [sq_abs] at this
      linarith
    linarith
  have hsin_le : |Real.sin θ| ≤ |θ| := Real.abs_sin_le_abs
  have hsin_bounds : -|θ| ≤ Real.sin θ ∧ Real.sin θ ≤ |θ| := abs_le.mp hsin_le
  refine ⟨fun k ↦ ?_, (norm_rotateWeight_eq w hij θ).trans hw.2⟩
  by_cases hki : k = i
  · subst hki
    rw [rotateWeight_apply_left]
    nlinarith
  · by_cases hkj : k = j
    · subst hkj
      rw [rotateWeight_apply_right w (Ne.symm hki)]
      have hwi_mul : w i * |θ| < w k / 2 := by
        have hlt := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * w i)).mp hθ_rat
        linarith
      nlinarith
    · rw [rotateWeight_apply_of_ne w hki hkj]
      exact hw.1 k

end PlaneRotation

/-! ### Sign Fiber and Multiset Upper Median -/

section FiberAndUpperMedian

/-- Sign fiber `\mathcal{F}_x(w) = \{b \in \{\pm 1\}^n : S(w, b) = x\}`. -/
@[expose] noncomputable def signFiber {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (x : ℝ) :
    Finset (Fin n → Bool) := by
  classical exact Finset.univ.filter (fun b ↦ cubeSum w b = x)

/-- Unfolding formula for `signFiber`. -/
theorem signFiber_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (x : ℝ) :
    signFiber w x = @Finset.filter (Fin n → Bool) (fun b ↦ cubeSum w b = x)
      (Classical.decPred _) Finset.univ := by
  classical rfl

/-- Membership characterization for `signFiber`. -/
@[simp, grind =]
theorem mem_signFiber {n : ℕ} {w : EuclideanSpace ℝ (Fin n)} {x : ℝ} {b : Fin n → Bool} :
    b ∈ signFiber w x ↔ cubeSum w b = x := by
  classical
  simp [signFiber_def]

/-- Upper median `\mathrm{med}^+(s)` of a finite multiset `s` of real numbers: the element at
0-based index `s.card / 2` in the nondecreasing sorted list `s.sort (· ≤ ·)`
(and `0` when `s = 0`). -/
noncomputable def upperMedian (s : Multiset ℝ) : ℝ := by
  classical
  exact if h : s = 0 then 0 else
    (s.sort (· ≤ ·))[s.card / 2]'(by
      rw [Multiset.length_sort]
      exact Nat.div_lt_self (Multiset.card_pos.mpr h) (by decide))

/-- Unfolding formula for `upperMedian` on a nonempty multiset. -/
theorem upperMedian_of_ne_zero {s : Multiset ℝ} (hs : s ≠ 0) :
    upperMedian s =
      (s.sort (· ≤ ·))[s.card / 2]'(by
        rw [Multiset.length_sort]
        exact Nat.div_lt_self (Multiset.card_pos.mpr hs) (by decide)) := by
  classical
  simp [upperMedian, hs]

/-- On an empty multiset, `upperMedian 0 = 0`. -/
@[simp, grind =]
theorem upperMedian_zero : upperMedian 0 = 0 := by
  classical
  simp [upperMedian]

/-- If a nonempty multiset `s : Multiset ℝ` is supported entirely on a single constant `x`, then
`upperMedian s = x`. -/
theorem upperMedian_eq_const_of_forall_eq {s : Multiset ℝ} (hs : s ≠ 0) {x : ℝ}
    (hx : ∀ y ∈ s, y = x) :
    upperMedian s = x := by
  rw [upperMedian_of_ne_zero hs]
  have hmem : (s.sort (· ≤ ·))[s.card / 2]'(by
      rw [Multiset.length_sort]
      exact Nat.div_lt_self (Multiset.card_pos.mpr hs) (by decide)) ∈ s := by
    rw [← Multiset.mem_sort (· ≤ ·)]
    exact List.getElem_mem _
  exact hx _ hmem

/-- Sharp deterministic order-statistic criterion: if `s ≠ 0` and at least `(s.card + 1) / 2`
elements of `s` strictly exceed `x`, then `x < upperMedian s`. -/
theorem lt_upperMedian_of_half_le_gt {s : Multiset ℝ} (hs : s ≠ 0) {x : ℝ}
    (hmaj : (s.card + 1) / 2 ≤ (s.filter (fun y ↦ x < y)).card) :
    x < upperMedian s := by
  classical
  by_contra hle
  have hum_le : upperMedian s ≤ x := not_lt.mp hle
  let L : List ℝ := s.sort (· ≤ ·)
  have hlen : L.length = s.card := Multiset.length_sort (· ≤ ·)
  have hpos : 0 < s.card := Multiset.card_pos.mpr hs
  have hidx_lt : s.card / 2 < L.length := by
    rw [hlen]
    exact Nat.div_lt_self hpos (by decide)
  have hmid_le : L[s.card / 2]'hidx_lt ≤ x := by
    rwa [upperMedian_of_ne_zero hs] at hum_le
  have hpair : L.Pairwise (· ≤ ·) := Multiset.pairwise_sort s (· ≤ ·)
  have hpair_get := List.pairwise_iff_getElem.mp hpair
  have hprefix_le : ∀ m (hm : m < L.length), m ≤ s.card / 2 → L[m]'hm ≤ x := by
    intro m hm hmle
    rcases eq_or_lt_of_le hmle with rfl | hmlt
    · exact hmid_le
    · exact (hpair_get m (s.card / 2) hm hidx_lt hmlt).trans hmid_le
  have htake_empty : (L.take (s.card / 2 + 1)).filter (fun y ↦ decide (x < y)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro y hy
    obtain ⟨m, hm_take, rfl⟩ := List.mem_iff_getElem.mp hy
    rw [List.length_take] at hm_take
    have hm_len : m < L.length := lt_of_lt_of_le hm_take (Nat.min_le_right _ _)
    have hm_le : m ≤ s.card / 2 := Nat.lt_succ_iff.mp
      (lt_of_lt_of_le hm_take (Nat.min_le_left _ _))
    rw [List.getElem_take]
    simp only [decide_eq_true_eq, not_lt]
    exact hprefix_le m hm_len hm_le
  have hfilt_card : (s.filter (fun y ↦ x < y)).card ≤ s.card - (s.card / 2 + 1) := by
    have hcoe : (s.filter (fun y ↦ x < y)).card =
        (L.filter (fun y ↦ decide (x < y))).length := by
      have hseq : (L : Multiset ℝ) = s := Multiset.sort_eq s (· ≤ ·)
      rw [← hseq, Multiset.filter_coe, Multiset.coe_card]
    rw [hcoe, ← List.take_append_drop (s.card / 2 + 1) L, List.filter_append,
      List.length_append, htake_empty, List.length_nil, zero_add]
    exact (List.length_filter_le _ _).trans (by rw [List.length_drop, hlen])
  omega

/-- Strict-majority order-statistic criterion: if `s ≠ 0` and `(s.filter (fun y ↦ x < y)).card >
s.card / 2`, then `x < upperMedian s`. -/
theorem lt_upperMedian_of_majority_gt {s : Multiset ℝ} (hs : s ≠ 0) {x : ℝ}
    (hmaj : s.card / 2 < (s.filter (fun y ↦ x < y)).card) :
    x < upperMedian s :=
  lt_upperMedian_of_half_le_gt hs (by omega)

end FiberAndUpperMedian

/-! ### Equalisation Lemma and Counterexample to the Bias Step -/

section EqualisationLemma

/-- Exact change in `cubeSum` under a two-coordinate plane rotation `rotateWeight w i j θ`. -/
theorem cubeSum_rotateWeight_sub {n : ℕ} (w : EuclideanSpace ℝ (Fin n))
    {i j : Fin n} (hij : i ≠ j) (θ : ℝ) (b : Fin n → Bool) :
    cubeSum (rotateWeight w i j θ) b - cubeSum w b =
      (Real.cos θ - 1) * (w i * rademacherSign (b i) + w j * rademacherSign (b j)) +
        Real.sin θ * (w j * rademacherSign (b i) - w i * rademacherSign (b j)) := by
  rw [cubeSum_def, cubeSum_def]
  have hsplit : ∀ v : EuclideanSpace ℝ (Fin n),
      ∑ k : Fin n, v k * rademacherSign (b k) =
        v i * rademacherSign (b i) + (v j * rademacherSign (b j) +
          ∑ k ∈ (Finset.univ.erase i).erase j, v k * rademacherSign (b k)) := by
    intro v
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    exact (Finset.add_sum_erase (Finset.univ.erase i) _
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)).symm
  rw [hsplit (rotateWeight w i j θ), hsplit w]
  have hrest :
      ∑ k ∈ (Finset.univ.erase i).erase j, rotateWeight w i j θ k * rademacherSign (b k) =
        ∑ k ∈ (Finset.univ.erase i).erase j, w k * rademacherSign (b k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [rotateWeight_apply_of_ne w hki hkj θ]
  rw [hrest, rotateWeight_apply_left, rotateWeight_apply_right w hij]
  ring

/-- Derivative at `θ = 0` of `θ ↦ cubeSum (rotateWeight w i j θ) b` (`\eqref{eq:slope}`,
`lines 134–137`): `(d/dθ)|_{θ=0} S(w(θ), ε) = w_j ε_i - w_i ε_j`. -/
theorem hasDerivAt_cubeSum_rotateWeight_zero {n : ℕ} (w : EuclideanSpace ℝ (Fin n))
    {i j : Fin n} (hij : i ≠ j) (b : Fin n → Bool) :
    HasDerivAt (fun θ ↦ cubeSum (rotateWeight w i j θ) b)
      (w j * rademacherSign (b i) - w i * rademacherSign (b j)) 0 := by
  have hcos : HasDerivAt (fun θ : ℝ ↦ (Real.cos θ - 1) *
      (w i * rademacherSign (b i) + w j * rademacherSign (b j))) 0 0 := by
    simpa using ((Real.hasDerivAt_cos 0).sub_const 1).mul_const
      (w i * rademacherSign (b i) + w j * rademacherSign (b j))
  have hsin : HasDerivAt (fun θ : ℝ ↦ Real.sin θ *
      (w j * rademacherSign (b i) - w i * rademacherSign (b j)))
      (w j * rademacherSign (b i) - w i * rademacherSign (b j)) 0 := by
    simpa using (Real.hasDerivAt_sin 0).mul_const
      (w j * rademacherSign (b i) - w i * rademacherSign (b j))
  have hsum := (hasDerivAt_const 0 (cubeSum w b)).add (hcos.add hsin)
  simp only [Pi.add_def, zero_add] at hsum
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ ↦ ?_)
  linarith [cubeSum_rotateWeight_sub w hij θ b]

/-- **Equalisation Lemma** (`\label{lem:equalisation}`): if `w` is a unit nonnegative weight vector,
`x` is a mass point (`(signFiber w x).Nonempty`), and `0 < w j < w i` (`i ≠ j`), then for a
suitable sign `σ ∈ \{+1, -1\}` and all sufficiently small `θ > 0`, `rotateWeight w i j (σ * θ)` is
unit nonnegative and strictly increases the upper median of the image of `signFiber w x` above `x`.
-/
theorem equalisation_lemma {n : ℕ} {w : EuclideanSpace ℝ (Fin n)}
    (hw : IsUnitNonnegWeight w) {x : ℝ} (hsupp : (signFiber w x).Nonempty)
    {i j : Fin n} (hij : i ≠ j) (hwj_pos : 0 < w j) (hwji : w j < w i) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ δ > 0, ∀ θ ∈ Set.Ioo 0 δ,
      IsUnitNonnegWeight (rotateWeight w i j (σ * θ)) ∧
        x < upperMedian ((signFiber w x).val.map (cubeSum (rotateWeight w i j (σ * θ)))) := by
  classical
  have hwi_pos : 0 < w i := hwj_pos.trans hwji
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := isUnitNonnegWeight_rotateWeight_of_lt hw hij hwj_pos hwji
  let δ : ℝ := min δ₀ (min (1 / 2) ((w i - w j) / (w i + w j)))
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (lt_min (by norm_num) (by positivity))
  have hstep : ∀ (σ : ℝ) (θ : ℝ) (b : Fin n → Bool),
      (σ = 1 ∨ σ = -1) → θ ∈ Set.Ioo 0 δ → b ∈ signFiber w x →
      0 < σ * (w j * rademacherSign (b i) - w i * rademacherSign (b j)) →
      x < cubeSum (rotateWeight w i j (σ * θ)) b := by
    intro σ θ b hσ hθ hb hlin_pos
    have hθ_pos : 0 < θ := hθ.1
    have hθ_lt : θ < δ := hθ.2
    have hθ_half : θ < 1 / 2 := lt_of_lt_of_le hθ_lt
      ((min_le_right _ _).trans (min_le_left _ _))
    have hθ_gap : θ < (w i - w j) / (w i + w j) := lt_of_lt_of_le hθ_lt
      ((min_le_right _ _).trans (min_le_right _ _))
    have hcos_bounds : -θ ^ 2 / 2 ≤ Real.cos (σ * θ) - 1 ∧ Real.cos (σ * θ) - 1 ≤ 0 := by
      have hsq_eq : (σ * θ) ^ 2 = θ ^ 2 := by
        rcases hσ with rfl | rfl <;> ring
      have h1 := Real.one_sub_sq_div_two_le_cos (x := σ * θ)
      rw [hsq_eq] at h1
      exact ⟨by linarith, by linarith [Real.cos_le_one (σ * θ)]⟩
    have hsin_gt : (3 / 4 : ℝ) * θ < Real.sin θ := by
      have h1 := Real.sin_gt_sub_cube hθ_pos
      have hcube : θ ^ 3 ≤ (1 / 4 : ℝ) * θ := by nlinarith
      linarith
    have hsin_sigma : Real.sin (σ * θ) = σ * Real.sin θ := by
      rcases hσ with rfl | rfl
      · simp
      · simp [Real.sin_neg]
    have hquad_bd :
        |w i * rademacherSign (b i) + w j * rademacherSign (b j)| ≤ w i + w j := by
      calc |w i * rademacherSign (b i) + w j * rademacherSign (b j)|
          ≤ |w i * rademacherSign (b i)| + |w j * rademacherSign (b j)| := abs_add_le _ _
        _ = w i + w j := by
            rw [abs_mul, abs_mul, abs_rademacherSign, abs_rademacherSign,
              abs_of_pos hwi_pos, abs_of_pos hwj_pos, mul_one, mul_one]
    have hquad_pair :
        -(w i + w j) ≤ w i * rademacherSign (b i) + w j * rademacherSign (b j) ∧
          w i * rademacherSign (b i) + w j * rademacherSign (b j) ≤ w i + w j :=
      abs_le.mp hquad_bd
    have hslope_ge :
        w i - w j ≤ σ * (w j * rademacherSign (b i) - w i * rademacherSign (b j)) := by
      cases hbi : b i <;> cases hbj : b j <;> rcases hσ with rfl | rfl <;>
        simp only [hbi, hbj, rademacherSign_true, rademacherSign_false] at hlin_pos ⊢ <;>
        linarith
    have hdiff := cubeSum_rotateWeight_sub w hij (σ * θ) b
    have hbx : cubeSum w b = x := mem_signFiber.mp hb
    rw [hbx, hsin_sigma] at hdiff
    have hquad_term :
        -(θ ^ 2 / 2) * (w i + w j) ≤
          (Real.cos (σ * θ) - 1) *
            (w i * rademacherSign (b i) + w j * rademacherSign (b j)) := by
      nlinarith
    have hlin_term :
        (3 / 4 : ℝ) * θ * (w i - w j) ≤
          σ * Real.sin θ * (w j * rademacherSign (b i) - w i * rademacherSign (b j)) := by
      have hprod : σ * Real.sin θ * (w j * rademacherSign (b i) - w i * rademacherSign (b j)) =
          Real.sin θ * (σ * (w j * rademacherSign (b i) - w i * rademacherSign (b j))) := by ring
      rw [hprod]
      nlinarith [Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.two_le_pi])]
    have hstrict : (θ ^ 2 / 2) * (w i + w j) < (3 / 4 : ℝ) * θ * (w i - w j) := by
      have hgap_mul : θ * (w i + w j) < w i - w j :=
        (lt_div_iff₀ (by positivity : (0 : ℝ) < w i + w j)).mp hθ_gap
      nlinarith
    linarith
  let F := signFiber w x
  let F_true := F.filter (fun b ↦ b j = true)
  let F_false := F.filter (fun b ↦ b j = false)
  have hpart : F_true.card + F_false.card = F.card := by
    have hneg : F_false = F.filter (fun b ↦ ¬ b j = true) := by
      ext b
      simp [F_false]
    rw [hneg]
    exact Finset.card_filter_add_card_filter_not (fun b : Fin n → Bool ↦ b j = true)
  have hF_pos : 1 ≤ F.card := Finset.card_pos.mpr hsupp
  have hmaj_cases : (F.card + 1) / 2 ≤ F_true.card ∨ (F.card + 1) / 2 ≤ F_false.card := by
    omega
  have hr_le1 : ∀ b : Bool, rademacherSign b ≤ 1 := fun b ↦ by cases b <;> simp
  have hr_ge_m1 : ∀ b : Bool, -1 ≤ rademacherSign b := fun b ↦ by cases b <;> simp
  rcases hmaj_cases with htrue | hfalse
  · refine ⟨-1, Or.inr rfl, δ, hδ_pos, fun θ hθ ↦ ⟨?_, ?_⟩⟩
    · refine hδ₀ (-1 * θ) ?_
      rw [abs_mul, abs_neg, abs_one, one_mul, abs_of_pos hθ.1]
      exact lt_of_lt_of_le hθ.2 (min_le_left _ _)
    · refine lt_upperMedian_of_half_le_gt (by simpa [F] using hsupp.ne_empty) ?_
      rw [Multiset.card_map]
      refine htrue.trans ?_
      rw [Multiset.filter_map, Multiset.card_map]
      change (F.filter (fun b ↦ x < cubeSum (rotateWeight w i j (-1 * θ)) b)).card ≥ F_true.card
      refine Finset.card_le_card fun b hb ↦ ?_
      obtain ⟨hbF, hbj⟩ := Finset.mem_filter.mp hb
      refine Finset.mem_filter.mpr ⟨hbF, hstep (-1) θ b (Or.inr rfl) hθ hbF ?_⟩
      simp only [hbj, rademacherSign_true, neg_one_mul]
      nlinarith [hr_le1 (b i)]
  · refine ⟨1, Or.inl rfl, δ, hδ_pos, fun θ hθ ↦ ⟨?_, ?_⟩⟩
    · refine hδ₀ (1 * θ) ?_
      rw [one_mul, abs_of_pos hθ.1]
      exact lt_of_lt_of_le hθ.2 (min_le_left _ _)
    · refine lt_upperMedian_of_half_le_gt (by simpa [F] using hsupp.ne_empty) ?_
      rw [Multiset.card_map]
      refine hfalse.trans ?_
      rw [Multiset.filter_map, Multiset.card_map]
      change (F.filter (fun b ↦ x < cubeSum (rotateWeight w i j (1 * θ)) b)).card ≥ F_false.card
      refine Finset.card_le_card fun b hb ↦ ?_
      obtain ⟨hbF, hbj⟩ := Finset.mem_filter.mp hb
      refine Finset.mem_filter.mpr ⟨hbF, hstep 1 θ b (Or.inl rfl) hθ hbF ?_⟩
      simp only [hbj, rademacherSign_false, one_mul]
      nlinarith [hr_ge_m1 (b i)]

/-- Contrapositive of `equalisation_lemma` (lines 123–124): any unit nonnegative weight vector `w`
that locally maximizes the fiberwise upper median at a mass point `x` must have all its strictly
positive coordinates equal. -/
theorem no_unequal_nonzero_of_local_max_fiber_upperMedian {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n)} (hw : IsUnitNonnegWeight w)
    {x : ℝ} (hsupp : (signFiber w x).Nonempty)
    (hloc : ∃ ε > 0, ∀ w' : EuclideanSpace ℝ (Fin n),
      IsUnitNonnegWeight w' → ‖w' - w‖ < ε →
        upperMedian ((signFiber w x).val.map (cubeSum w')) ≤
          upperMedian ((signFiber w x).val.map (cubeSum w))) :
    ∀ i j : Fin n, 0 < w i → 0 < w j → w i = w j := by
  have hF_ne : (signFiber w x).val ≠ 0 := by
    intro h0
    have : (signFiber w x).card = 0 := congrArg Multiset.card h0
    linarith [Finset.card_pos.mpr hsupp]
  have hum_w : upperMedian ((signFiber w x).val.map (cubeSum w)) = x := by
    refine upperMedian_eq_const_of_forall_eq (by simp [hF_ne]) fun y hy ↦ ?_
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hy
    exact mem_signFiber.mp hb
  have hordered : ∀ a b : Fin n, 0 < w b → w b < w a → False := by
    intro a b hwb_pos hwba
    have hab : a ≠ b := fun h ↦ by subst h; linarith
    obtain ⟨σ, hσ, δ, hδ_pos, hrot⟩ := equalisation_lemma hw hsupp hab hwb_pos hwba
    obtain ⟨ε, hε_pos, hmax⟩ := hloc
    let θ : ℝ := min (δ / 2) (ε / 2)
    have hθ_pos : 0 < θ := lt_min (half_pos hδ_pos) (half_pos hε_pos)
    have hθ_mem : θ ∈ Set.Ioo 0 δ :=
      ⟨hθ_pos, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)⟩
    obtain ⟨hw'_unit, hum_gt⟩ := hrot θ hθ_mem
    have hdist : ‖rotateWeight w a b (σ * θ) - w‖ < ε := by
      calc ‖rotateWeight w a b (σ * θ) - w‖
          ≤ |σ * θ| := norm_rotateWeight_sub_le hw.2 hab (σ * θ)
        _ = θ := by
            rcases hσ with rfl | rfl <;> simp [abs_of_pos hθ_pos]
        _ ≤ ε / 2 := min_le_right _ _
        _ < ε := half_lt_self hε_pos
    have hum_le := hmax (rotateWeight w a b (σ * θ)) hw'_unit hdist
    linarith
  intro i j hwi hwij
  rcases lt_trichotomy (w i) (w j) with hlt | heq | hgt
  · exact False.elim (hordered j i hwi hlt)
  · exact heq
  · exact False.elim (hordered i j hwij hgt)

/-- Equal-weight formulation of `no_unequal_nonzero_of_local_max_fiber_upperMedian`: any unit
nonnegative weight vector `w` that locally maximizes the fiberwise upper median at a mass point
`x` satisfies `IsEqualWeightVec w`. -/
theorem isEqualWeightVec_of_local_max_fiber_upperMedian {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n)} (hw : IsUnitNonnegWeight w)
    {x : ℝ} (hsupp : (signFiber w x).Nonempty)
    (hloc : ∃ ε > 0, ∀ w' : EuclideanSpace ℝ (Fin n),
      IsUnitNonnegWeight w' → ‖w' - w‖ < ε →
        upperMedian ((signFiber w x).val.map (cubeSum w')) ≤
          upperMedian ((signFiber w x).val.map (cubeSum w))) :
    IsEqualWeightVec w :=
  ⟨hw, no_unequal_nonzero_of_local_max_fiber_upperMedian hw hsupp hloc⟩

/-- Non-degenerate `Fin 2` non-vacuity witness for
`no_unequal_nonzero_of_local_max_fiber_upperMedian` and
`isEqualWeightVec_of_local_max_fiber_upperMedian`: for `w = equalWeightVec 2 2 = (1/√2, 1/√2)` and
`x = √2`, `signFiber w x = {![true, true]}` is nonempty and `w` globally (hence locally) maximizes
the fiberwise upper median over all unit nonnegative weight vectors `w'`. -/
theorem exists_local_max_fiber_upperMedian_witness :
    let w : EuclideanSpace ℝ (Fin 2) := equalWeightVec 2 2
    let x : ℝ := Real.sqrt 2
    IsUnitNonnegWeight w ∧
      0 < x ∧
      (signFiber w x).Nonempty ∧
      (∃ ε > 0, ∀ w' : EuclideanSpace ℝ (Fin 2),
        IsUnitNonnegWeight w' → ‖w' - w‖ < ε →
          upperMedian ((signFiber w x).val.map (cubeSum w')) ≤
            upperMedian ((signFiber w x).val.map (cubeSum w))) := by
  intro w x
  have hunit : IsUnitNonnegWeight w := isUnitNonnegWeight_equalWeightVec (by decide) le_rfl
  have hx_pos : 0 < x := Real.sqrt_pos.mpr (by norm_num)
  have hw0 : w 0 = 1 / Real.sqrt 2 := by simp [w, equalWeightVec_apply]
  have hw1 : w 1 = 1 / Real.sqrt 2 := by simp [w, equalWeightVec_apply]
  have hsq2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsum_two : 1 / Real.sqrt 2 + 1 / Real.sqrt 2 = x := by
    change 1 / Real.sqrt 2 + 1 / Real.sqrt 2 = Real.sqrt 2
    field_simp [hsq2_ne]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hsum_val : ∀ b : Fin 2 → Bool,
      cubeSum w b =
        (if b 0 then (1 / Real.sqrt 2 : ℝ) else -(1 / Real.sqrt 2)) +
          (if b 1 then (1 / Real.sqrt 2 : ℝ) else -(1 / Real.sqrt 2)) := by
    intro b
    rw [cubeSum_def, Fin.sum_univ_two, hw0, hw1]
    cases hb0 : b 0 <;> cases hb1 : b 1 <;> simp
  have hfiber_eq : signFiber w x = {![true, true]} := by
    ext b
    rw [mem_signFiber, Finset.mem_singleton, hsum_val]
    have hsum_two_inv : (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ = x := by
      simpa [one_div] using hsum_two
    have hb_cases : b = ![true, true] ∨ b = ![true, false] ∨
        b = ![false, true] ∨ b = ![false, false] := by
      cases hb0 : b 0 <;> cases hb1 : b 1
      · right; right; right; ext i; fin_cases i <;> simp [hb0, hb1]
      · right; right; left; ext i; fin_cases i <;> simp [hb0, hb1]
      · right; left; ext i; fin_cases i <;> simp [hb0, hb1]
      · left; ext i; fin_cases i <;> simp [hb0, hb1]
    rcases hb_cases with rfl | rfl | rfl | rfl <;>
      constructor <;> intro h <;> simp at h ⊢ <;> linarith [hsum_two_inv, hx_pos]
  have hum_eq : ∀ v : EuclideanSpace ℝ (Fin 2),
      upperMedian ((signFiber w x).val.map (cubeSum v)) = v 0 + v 1 := by
    intro v
    have hmap_ne : (signFiber w x).val.map (cubeSum v) ≠ 0 := by
      rw [hfiber_eq]
      simp
    have hconst : upperMedian ((signFiber w x).val.map (cubeSum v)) = cubeSum v ![true, true] := by
      refine upperMedian_eq_const_of_forall_eq hmap_ne fun y hy ↦ ?_
      rw [hfiber_eq] at hy
      simp only [Finset.singleton_val, Multiset.mem_map, Multiset.mem_singleton,
        exists_eq_left] at hy
      exact hy.symm
    rw [hconst, cubeSum_def, Fin.sum_univ_two]
    simp
  refine ⟨hunit, hx_pos, by rw [hfiber_eq]; exact Finset.singleton_nonempty _,
    ⟨1, by norm_num, fun w' hw' _ ↦ ?_⟩⟩
  rw [hum_eq w', hum_eq w, hw0, hw1, hsum_two]
  have hw'_sq : w' 0 ^ 2 + w' 1 ^ 2 = 1 := by
    simpa [Fin.sum_univ_two] using ((isUnitNonnegWeight_iff w').mp hw').2
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [sq_nonneg (w' 0 - w' 1)]

/-- **Counterexample to intermediate claim `\eqref{eq:bias}`** (`arXiv:2508.13226v4`, line 142):
for `n = 2`, `w = (4/5, 3/5)` (`0 < w_1 < w_0`, `‖w‖₂ = 1`), and positive mass point `x = 1/5 > 0`,
the fiber `\mathcal{F}_{1/5}(w)` consists solely of `(+1, -1)` with event probability `1/4`, so
`\varepsilon_1 = +1` occurs zero times on `{S(w) = 1/5}`
(`\PP(\varepsilon_1 = +1 \mid S(w) = 1/5) = 0 ≤ 1/2`). -/
theorem bias_inequality_counterexample :
    let w : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![4 / 5, 3 / 5]
    IsUnitNonnegWeight w ∧
      (0 : ℝ) < 1 / 5 ∧
      0 < w 1 ∧
      w 1 < w 0 ∧
      (signFiber w (1 / 5)).Nonempty ∧
      ((signFiber w (1 / 5)).filter (fun b ↦ b 1 = true)).card = 0 ∧
      ((signFiber w (1 / 5)).filter (fun b ↦ b 1 = false)).card = 1 ∧
      (uniformBoolCubeMeasure (Fin 2)).real {b | cubeSum w b = 1 / 5} = 1 / 4 ∧
      (uniformBoolCubeMeasure (Fin 2)).real {b | cubeSum w b = 1 / 5 ∧ b 1 = true} /
        (uniformBoolCubeMeasure (Fin 2)).real {b | cubeSum w b = 1 / 5} = 0 := by
  intro w
  have hw0 : w 0 = 4 / 5 := rfl
  have hw1 : w 1 = 3 / 5 := rfl
  have hunit : IsUnitNonnegWeight w := by
    rw [isUnitNonnegWeight_iff, Fin.sum_univ_two, hw0, hw1]
    refine ⟨fun i ↦ ?_, by norm_num⟩
    fin_cases i <;> simp [hw0, hw1] <;> norm_num
  have hsum_val : ∀ b : Fin 2 → Bool,
      cubeSum w b =
        (if b 0 then (4 / 5 : ℝ) else -4 / 5) + (if b 1 then (3 / 5 : ℝ) else -3 / 5) := by
    intro b
    rw [cubeSum_def, Fin.sum_univ_two, hw0, hw1]
    cases hb0 : b 0 <;> cases hb1 : b 1 <;> simp <;> ring
  have hfiber_eq : signFiber w (1 / 5) = {![true, false]} := by
    ext b
    rw [mem_signFiber, Finset.mem_singleton, hsum_val]
    have hb_cases : b = ![true, true] ∨ b = ![true, false] ∨
        b = ![false, true] ∨ b = ![false, false] := by
      cases hb0 : b 0 <;> cases hb1 : b 1
      · right; right; right; ext i; fin_cases i <;> simp [hb0, hb1]
      · right; right; left; ext i; fin_cases i <;> simp [hb0, hb1]
      · right; left; ext i; fin_cases i <;> simp [hb0, hb1]
      · left; ext i; fin_cases i <;> simp [hb0, hb1]
    rcases hb_cases with rfl | rfl | rfl | rfl <;>
      constructor <;> intro h <;> simp at h ⊢ <;> linarith
  have hcard_true : ((signFiber w (1 / 5)).filter (fun b ↦ b 1 = true)).card = 0 := by
    rw [hfiber_eq]
    decide
  have hcard_false : ((signFiber w (1 / 5)).filter (fun b ↦ b 1 = false)).card = 1 := by
    rw [hfiber_eq]
    decide
  have hden_prob : (uniformBoolCubeMeasure (Fin 2)).real {b | cubeSum w b = 1 / 5} = 1 / 4 := by
    rw [uniformBoolCubeMeasure_real_apply, Fintype.card_fin]
    have hset : {b : Fin 2 → Bool | cubeSum w b = 1 / 5} =
        ({![true, false]} : Set (Fin 2 → Bool)) := by
      ext b
      simpa [Set.mem_singleton_iff, Finset.mem_singleton] using
        (Finset.ext_iff.mp hfiber_eq b)
    rw [hset, Set.ncard_singleton]
    norm_num
  have hprob_zero :
      (uniformBoolCubeMeasure (Fin 2)).real {b | cubeSum w b = 1 / 5 ∧ b 1 = true} /
        (uniformBoolCubeMeasure (Fin 2)).real {b | cubeSum w b = 1 / 5} = 0 := by
    have hemp : {b : Fin 2 → Bool | cubeSum w b = 1 / 5 ∧ b 1 = true} = ∅ := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩
      have hb_mem : b ∈ signFiber w (1 / 5) := mem_signFiber.mpr h1
      rw [hfiber_eq, Finset.mem_singleton] at hb_mem
      subst hb_mem
      simp at h2
    rw [hemp, measureReal_empty, zero_div]
  refine ⟨hunit, by norm_num, ?_, ?_, ?_, hcard_true, hcard_false, hden_prob, hprob_zero⟩
  · rw [hw1]; norm_num
  · rw [hw0, hw1]; norm_num
  · rw [hfiber_eq]; exact Finset.singleton_nonempty _

end EqualisationLemma

/-! ### Theorem 1 (`\label{thm:main}`): Unconditional Proofs in Dimensions `n = 1` and `n = 2` -/

section MainTheorem

/-- **Theorem 1 (`\label{thm:main}`) in dimension `n = 1`**: for every unit nonnegative weight
`w : EuclideanSpace ℝ (Fin 1)` and `t : ℝ`, `midTail w t ≤ maxEqualWeightMidTail 1 t`. -/
theorem thm_main_dim1 (w : EuclideanSpace ℝ (Fin 1)) (hw : IsUnitNonnegWeight w)
    (t : ℝ) :
    midTail w t ≤ maxEqualWeightMidTail 1 t := by
  have hw0 : w = equalWeightVec 1 1 := by
    rw [isUnitNonnegWeight_iff, Fin.sum_univ_one] at hw
    have hw0_eq : w 0 = 1 := by nlinarith [hw.1 0, hw.2]
    ext i
    fin_cases i
    simp [equalWeightVec_apply, hw0_eq]
  rw [hw0, midTail_equalWeightVec le_rfl]
  exact equalWeightMidTail_le_maxEqualWeightMidTail le_rfl le_rfl t

private lemma midTail_fin2_formula (w : EuclideanSpace ℝ (Fin 2))
    (hw1 : 0 ≤ w 1) (hw10 : w 1 ≤ w 0) {t : ℝ} (ht : 0 < t) :
    midTail w t =
      (if t < w 0 + w 1 then (1 / 4 : ℝ) else if w 0 + w 1 = t then 1 / 8 else 0) +
        (if t < w 0 - w 1 then (1 / 4 : ℝ) else if w 0 - w 1 = t then 1 / 8 else 0) := by
  have hsum_val : ∀ b : Fin 2 → Bool,
      cubeSum w b =
        (if b 0 then w 0 else -w 0) + (if b 1 then w 1 else -w 1) := by
    intro b
    rw [cubeSum_def, Fin.sum_univ_two]
    cases hb0 : b 0 <;> cases hb1 : b 1 <;> simp
  have hcount : ∀ P : ℝ → Prop, [DecidablePred P] →
      ((Finset.univ.filter (fun b : Fin 2 → Bool ↦ P (cubeSum w b))).card : ℝ) =
        (if P (w 0 + w 1) then (1 : ℝ) else 0) + (if P (w 0 - w 1) then 1 else 0) +
          (if P (-(w 0 - w 1)) then 1 else 0) + (if P (-(w 0 + w 1)) then 1 else 0) := by
    intro P _
    have huniv_eq : (Finset.univ : Finset (Fin 2 → Bool)) =
        {![true, true], ![true, false], ![false, true], ![false, false]} := by
      ext b
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases hb0 : b 0 <;> cases hb1 : b 1
      · right; right; right; ext i; fin_cases i <;> simp [hb0, hb1]
      · right; right; left; ext i; fin_cases i <;> simp [hb0, hb1]
      · right; left; ext i; fin_cases i <;> simp [hb0, hb1]
      · left; ext i; fin_cases i <;> simp [hb0, hb1]
    rw [huniv_eq]
    simp only [Finset.filter_insert, Finset.filter_singleton]
    have hnd1 : (![true, true] : Fin 2 → Bool) ∉
        ({![true, false], ![false, true], ![false, false]} : Finset (Fin 2 → Bool)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h)
      · have := congrFun h 1; simp at this
      · have := congrFun h 0; simp at this
      · have := congrFun h 0; simp at this
    have hnd2 : (![true, false] : Fin 2 → Bool) ∉
        ({![false, true], ![false, false]} : Finset (Fin 2 → Bool)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · have := congrFun h 0; simp at this
      · have := congrFun h 0; simp at this
    have hnd3 : (![false, true] : Fin 2 → Bool) ∉
        ({![false, false]} : Finset (Fin 2 → Bool)) := by
      simp only [Finset.mem_singleton]
      intro h
      have := congrFun h 1; simp at this
    have hv1 : cubeSum w ![true, true] = w 0 + w 1 := by simp [hsum_val]
    have hv2 : cubeSum w ![true, false] = w 0 - w 1 := by simp [hsum_val]; ring
    have hv3 : cubeSum w ![false, true] = -(w 0 - w 1) := by simp [hsum_val]; ring
    have hv4 : cubeSum w ![false, false] = -(w 0 + w 1) := by simp [hsum_val]; ring
    rw [hv1, hv2, hv3, hv4]
    split_ifs with hp1 hp2 hp3 hp4 <;> simp [hnd1, hnd2, hnd3] <;> ring
  rw [midTail_eq_sum_cube, hcount (fun y ↦ t < y), hcount (fun y ↦ y = t)]
  have hneg1 : ¬ (t < -(w 0 - w 1)) := by linarith
  have hneg2 : ¬ (t < -(w 0 + w 1)) := by linarith
  have hneg3 : -(w 0 - w 1) ≠ t := by linarith
  have hneg4 : -(w 0 + w 1) ≠ t := by linarith
  simp only [hneg1, hneg2, hneg3, hneg4, ↓reduceIte, add_zero]
  norm_num
  split_ifs <;> linarith

private lemma equalWeightMidTail_one_of_pos {t : ℝ} (ht : 0 < t) :
    equalWeightMidTail 1 t =
      if t < 1 then (1 / 2 : ℝ) else if 1 = t then 1 / 4 else 0 := by
  rw [equalWeightMidTail_def, midTail_fin1_unit]
  have h1 : ¬ (t < -1) := by linarith
  have h2 : t ≠ -1 := by linarith
  simp only [h1, h2, ↓reduceIte]
  by_cases hlt1 : t < 1
  · simp [hlt1]
  · by_cases heq1 : t = 1
    · subst heq1; simp
    · have hne1 : (1 : ℝ) ≠ t := Ne.symm heq1
      simp [hlt1, heq1, hne1]

private lemma equalWeightMidTail_two_of_pos {t : ℝ} (ht : 0 < t) :
    equalWeightMidTail 2 t =
      if t < Real.sqrt 2 then (1 / 4 : ℝ) else if Real.sqrt 2 = t then 1 / 8 else 0 := by
  rw [← midTail_equalWeightVec (k := 2) (n := 2) le_rfl,
    midTail_fin2_formula (equalWeightVec 2 2) (by simp [equalWeightVec_apply])
      (by simp [equalWeightVec_apply]) ht]
  have h0 : equalWeightVec 2 2 0 = 1 / Real.sqrt 2 := by simp [equalWeightVec_apply]
  have h1 : equalWeightVec 2 2 1 = 1 / Real.sqrt 2 := by simp [equalWeightVec_apply]
  have hsum2 : equalWeightVec 2 2 0 + equalWeightVec 2 2 1 = Real.sqrt 2 := by
    rw [h0, h1]
    have hsq2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hsq2]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hsub2 : equalWeightVec 2 2 0 - equalWeightVec 2 2 1 = 0 := by
    rw [h0, h1, sub_self]
  rw [hsum2, hsub2]
  have h0_not_lt : ¬ (t < 0) := not_lt.mpr ht.le
  have h0_ne : (0 : ℝ) ≠ t := ht.ne
  simp [h0_not_lt, h0_ne]

private lemma thm_main_dim2_of_le (w : EuclideanSpace ℝ (Fin 2)) (hw : IsUnitNonnegWeight w)
    (hw10 : w 1 ≤ w 0) {t : ℝ} (ht : 0 < t) :
    midTail w t ≤ maxEqualWeightMidTail 2 t := by
  have hw_parts := (isUnitNonnegWeight_iff w).mp hw
  have h0_nn : 0 ≤ w 0 := hw_parts.1 0
  have h1_nn : 0 ≤ w 1 := hw_parts.1 1
  have hsq : w 0 ^ 2 + w 1 ^ 2 = 1 := by simpa [Fin.sum_univ_two] using hw_parts.2
  rw [midTail_fin2_formula w h1_nn hw10 ht]
  by_cases ht_diff : t ≤ w 0 - w 1
  · by_cases h1_zero : w 1 = 0
    · have hw0_eq : w 0 = 1 := by nlinarith
      have hle_ew1 :
          (if t < w 0 + w 1 then (1 / 4 : ℝ) else if w 0 + w 1 = t then 1 / 8 else 0) +
            (if t < w 0 - w 1 then (1 / 4 : ℝ) else if w 0 - w 1 = t then 1 / 8 else 0) ≤
            equalWeightMidTail 1 t := by
        rw [equalWeightMidTail_one_of_pos ht, hw0_eq, h1_zero, add_zero, sub_zero]
        split_ifs <;> linarith
      exact hle_ew1.trans (equalWeightMidTail_le_maxEqualWeightMidTail le_rfl (by decide) t)
    · have h1_pos : 0 < w 1 := lt_of_le_of_ne h1_nn (Ne.symm h1_zero)
      have h0_pos : 0 < w 0 := h1_pos.trans_le hw10
      have ht_lt_one : t < 1 := by
        have hsq_lt : t ^ 2 < 1 := by nlinarith
        nlinarith
      have h1_eq : equalWeightMidTail 1 t = 1 / 2 := by
        rw [equalWeightMidTail_one_of_pos ht]
        simp [ht_lt_one]
      have hle_ew1 :
          (if t < w 0 + w 1 then (1 / 4 : ℝ) else if w 0 + w 1 = t then 1 / 8 else 0) +
            (if t < w 0 - w 1 then (1 / 4 : ℝ) else if w 0 - w 1 = t then 1 / 8 else 0) ≤
            equalWeightMidTail 1 t := by
        rw [h1_eq]
        split_ifs <;> linarith
      exact hle_ew1.trans (equalWeightMidTail_le_maxEqualWeightMidTail le_rfl (by decide) t)
  · have hdiff_lt : w 0 - w 1 < t := not_le.mp ht_diff
    have hdiff_not_lt : ¬ (t < w 0 - w 1) := not_lt.mpr hdiff_lt.le
    have hdiff_ne : w 0 - w 1 ≠ t := hdiff_lt.ne
    simp only [hdiff_not_lt, hdiff_ne, ↓reduceIte, add_zero]
    have hsum_le_sqrt2 : w 0 + w 1 ≤ Real.sqrt 2 := by
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [sq_nonneg (w 0 - w 1)]
    have hle_ew2 :
        (if t < w 0 + w 1 then (1 / 4 : ℝ) else if w 0 + w 1 = t then 1 / 8 else 0) ≤
          equalWeightMidTail 2 t := by
      rw [equalWeightMidTail_two_of_pos ht]
      by_cases hlt2 : t < Real.sqrt 2
      · simp only [hlt2, ↓reduceIte]
        split_ifs <;> linarith
      · have hge2 : Real.sqrt 2 ≤ t := not_lt.mp hlt2
        have hnot_lt1 : ¬ (t < w 0 + w 1) := by linarith
        simp only [hlt2, hnot_lt1, ↓reduceIte]
        by_cases heq2 : Real.sqrt 2 = t
        · simp only [heq2, ↓reduceIte]
          split_ifs <;> linarith
        · have hgt2 : Real.sqrt 2 < t := lt_of_le_of_ne hge2 heq2
          have hne1 : w 0 + w 1 ≠ t := by linarith
          simp [heq2, hne1]
    exact hle_ew2.trans (equalWeightMidTail_le_maxEqualWeightMidTail (by decide) le_rfl t)

/-- **Theorem 1 (`\label{thm:main}`) in dimension `n = 2`**: for every unit nonnegative weight
`w : EuclideanSpace ℝ (Fin 2)` and `t > 0`, `midTail w t ≤ maxEqualWeightMidTail 2 t`. -/
theorem thm_main_dim2 (w : EuclideanSpace ℝ (Fin 2)) (hw : IsUnitNonnegWeight w)
    {t : ℝ} (ht : 0 < t) :
    midTail w t ≤ maxEqualWeightMidTail 2 t := by
  by_cases hw10 : w 1 ≤ w 0
  · exact thm_main_dim2_of_le w hw hw10 ht
  · let w' : EuclideanSpace ℝ (Fin 2) :=
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun i ↦ w (Equiv.swap 0 1 i))
    have hw'_unit : IsUnitNonnegWeight w' := by
      rw [isUnitNonnegWeight_iff, Fin.sum_univ_two] at hw ⊢
      refine ⟨fun i ↦ hw.1 _, ?_⟩
      simp only [w', WithLp.equiv_symm_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      linarith [hw.2]
    have hw'_10 : w' 1 ≤ w' 0 := by
      simp only [w', WithLp.equiv_symm_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
      exact (not_le.mp hw10).le
    calc midTail w t
        = midTail w' t := (midTail_comp_equiv w (Equiv.swap 0 1) t).symm
      _ ≤ maxEqualWeightMidTail 2 t := thm_main_dim2_of_le w' hw'_unit hw'_10 ht

end MainTheorem

end Papers.arxiv_2508_13226
