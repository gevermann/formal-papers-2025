module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kay Barshad, Yair Censor, Walaa Moursi,
   Tyler Weames, Henry Wolkowicz, "A necessary condition for the guarantee of the
   superiorization method", arXiv:2502.03867, https://arxiv.org/abs/2502.03867. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kay Barshad, Yair Censor, Walaa Moursi,
Tyler Weames, and Henry Wolkowicz, "A necessary condition for the guarantee of the
superiorization method", arXiv:2502.03867 (v1), https://arxiv.org/abs/2502.03867. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2502_03867/README.md.
-/

public import PaperLib.Optimization.FirstOrder.StringAveraging
public import Papers.arxiv_2502_03867.Defs

/-!
# Counterexample to Sufficiency of the Initialization Condition for Superiorized DSAP

This module formalizes the one-dimensional counterexample on `ℝ` from Kay Barshad, Yair Censor,
Walaa Moursi, Tyler Weames, and Henry Wolkowicz, *A necessary condition for the guarantee of the
superiorization method* (`arXiv:2502.03867v1`), demonstrating that the necessary initialization
distance lower bound for convergence of a superiorized Dynamic String-Averaging Projection (DSAP)
trajectory to the constrained minimum set is not sufficient:

- **Quadratic objective and subdifferential** (`example45Obj`): the convex continuous
  objective `φ(x) = x ^ 2` on `ℝ`, its global `20`-Lipschitz bound on `[0, 10]`, its local
  `1`-Lipschitz bound near `0` on `‖0 - y‖ < 1`, its singleton subdifferential `{2 * x}`, and unit
  negative subgradient direction `-1` at all strictly positive points `x > 0`.
- **Single-interval DSAP feasibility data** (`example45Cfam`,
  `example45Omega`, `example45Weight`): the singleton-indexed interval
  family `Fin 1 → Set ℝ` mapping to `[0, b]`, its nonemptiness, closedness, convexity, bounded
  regularity, constrained minimum set `constrainedMinSet (Set.Icc 0 b) example45Obj = {0}` (for
  `0 ≤ b`), membership in `boundedStringPairs (Fin 1) (1 / 2) 1`, and reduction of `stringAvgProj`
  to interval clamping `max 0 (min b x)`.
- **Unit-length dyadic step-size schedule** (`example45Nseq`,
  `example45Beta`): constant inner-loop length `N_k = 1` and dyadic step sizes
  `β_{k, n} = 2⁻¹ ^ k` with initial sum `1`, total double series `2`, and identically zero inner
  tail sum `c₀ * ∑ n ∈ Finset.Ico 1 (example45Nseq k), example45Beta k n = 0` (`N_k = 1`).
- **Explicit superiorized DSAP trajectory and counterexample regimes**
  (`example45Iter`, `example45Inner`, `example45Subgrad`,
  `example45Dir`, `example45_part1`, `example45_part2`):
  closed-form iterate representation `b - ∑ l ∈ Finset.Ico 1 k, (2 : ℝ)⁻¹ ^ l` for `k ≥ 1` whenever
  `1 ≤ b` and `b + 1 ≤ y₀`, convergence to `b - 1`, failure to reach `C_min = {0}` on `[0, 10]`
  with reference point `8` (`y^k → 9 ∉ {0}`) despite satisfying both the step-size gap `2 < 8` and
  the initialization lower bound `3 ≤ ‖y₀ - 8‖`, and analogous convergence to `2⁻¹ ∉ {0}` on
  `[0, 3 * 2⁻¹]` with reference point `1` when the step-size gap fails (`¬ (2 < 1)`) and the
  initialization bound holds trivially (`-2⁻¹ ≤ ‖y₀ - 1‖`).

## Main declarations

- `example45Obj`, `example45Obj_def`, `example45Obj_apply`,
  `convexOn_example45Obj`, `continuous_example45Obj`,
  `lipschitzOnWith_twenty_example45Obj`,
  `norm_example45Obj_sub_le_twenty_mul`,
  `abs_example45Obj_zero_sub_le_one_mul`,
  `hilbertSubdiff_example45Obj`,
  `subgradDirection_example45Obj_of_pos`.
- `example45Cfam`, `example45Cfam_def`,
  `example45Cfam_apply`, `nonempty_example45Cfam`,
  `isClosed_example45Cfam`, `convex_example45Cfam`,
  `iInter_example45Cfam`, `nonempty_iInter_example45Cfam`,
  `isBoundedlyRegularFamily_example45Cfam`,
  `constrainedMinSet_example45Obj`,
  `constrainedMinSet_iInter_example45Cfam`.
- `example45Omega`, `example45Weight`,
  `example45Omega_mem_boundedStringPairs`,
  `stringAvgProj_example45Cfam`.
- `example45Nseq`, `example45Beta`,
  `sum_range_example45Beta`, `sum_range_example45Beta_zero`,
  `summable_sum_example45Beta`, `tsum_sum_example45Beta`,
  `example45_tailSum_eq_zero`.
- `example45Iter`, `example45Inner`, `example45Subgrad`,
  `example45Subgrad_zero`, `example45Dir`,
  `example45Dir_zero_of_pos`, `isSuperiorizedDSAP_example45_of_pos`,
  `example45Iter_eq_sub_sum`, `example45Iter_pos`,
  `isSuperiorizedDSAP_example45`, `tendsto_example45Iter`,
  `example45_part1`, `notMem_constrainedMinSet_example45_ten`,
  `example45_part2`, `notMem_constrainedMinSet_example45_three_halves`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2502.03867v1`):

- Subsection 3.1: `abs_example45Obj_zero_sub_le_one_mul`,
  `example45_tailSum_eq_zero`.
- Section 4:
  `example45Obj`, `lipschitzOnWith_twenty_example45Obj`,
  `example45Cfam`, `constrainedMinSet_example45Obj`,
  `example45Omega`, `example45Weight`, `example45Nseq`,
  `example45Beta`, `tsum_sum_example45Beta`,
  `example45Iter`, `isSuperiorizedDSAP_example45_of_pos`,
  `example45_part1`, `example45_part2`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped NNReal InnerProductSpace Topology

namespace Papers.arxiv_2502_03867

open Optimization

/-! ### Quadratic Objective and Subdifferential on `ℝ` -/

/-- The quadratic objective function `φ(x) = x ^ 2` on `ℝ`. -/
def example45Obj (x : ℝ) : ℝ :=
  x ^ 2

/-- Definitional equality for `example45Obj`. -/
theorem example45Obj_def : example45Obj = fun x : ℝ ↦ x ^ 2 :=
  rfl

@[simp, grind =]
theorem example45Obj_apply (x : ℝ) : example45Obj x = x ^ 2 :=
  rfl

/-- Convexity of `example45Obj` on all of `ℝ`. -/
theorem convexOn_example45Obj : ConvexOn ℝ Set.univ example45Obj := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [example45Obj_apply, smul_eq_mul]
  have hdiff :
      a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 =
        a * b * (x - y) ^ 2 + (1 - (a + b)) * (a * x ^ 2 + b * y ^ 2) := by
    ring
  have hzero : 1 - (a + b) = 0 := by linarith
  rw [hzero, zero_mul, add_zero] at hdiff
  nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]

/-- Continuity of `example45Obj` on `ℝ`. -/
theorem continuous_example45Obj : Continuous example45Obj :=
  example45Obj_def ▸ continuous_pow 2

/-- On the compact interval `[0, 10]`, `example45Obj` is `20`-Lipschitz continuous. -/
theorem lipschitzOnWith_twenty_example45Obj :
    LipschitzOnWith 20 example45Obj (Set.Icc 0 10) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [NNReal.coe_ofNat, Real.dist_eq, Real.dist_eq, example45Obj_apply, example45Obj_apply,
    show x ^ 2 - y ^ 2 = (x + y) * (x - y) by ring, abs_mul]
  have hsum_le : |x + y| ≤ 20 := by
    rw [abs_of_nonneg (by linarith [hx.1, hy.1])]
    linarith [hx.2, hy.2]
  exact mul_le_mul_of_nonneg_right hsum_le (abs_nonneg _)

/-- Norm-inequality form of `20`-Lipschitz continuity of `example45Obj` on `[0, 10]`:
`‖example45Obj x - example45Obj x'‖ ≤ 20 * ‖x - x'‖` for all `x, x' ∈ Set.Icc 0 10`. -/
theorem norm_example45Obj_sub_le_twenty_mul {x x' : ℝ} (hx : x ∈ Set.Icc 0 10)
    (hx' : x' ∈ Set.Icc 0 10) :
    ‖example45Obj x - example45Obj x'‖ ≤ 20 * ‖x - x'‖ := by
  simpa [dist_eq_norm] using lipschitzOnWith_twenty_example45Obj.dist_le_mul x hx x' hx'

/-- Local `1`-Lipschitz bound for `example45Obj` around `0` on the open unit ball `‖0 - y‖ < 1`:
`|example45Obj 0 - example45Obj y| ≤ 1 * ‖(0 : ℝ) - y‖`. -/
theorem abs_example45Obj_zero_sub_le_one_mul {y : ℝ} (hy : ‖(0 : ℝ) - y‖ < 1) :
    |example45Obj 0 - example45Obj y| ≤ 1 * ‖(0 : ℝ) - y‖ := by
  have habs_lt : |y| < 1 := by simpa [Real.norm_eq_abs] using hy
  rw [example45Obj_apply, example45Obj_apply, sq, zero_mul, zero_sub, abs_neg, sq, abs_mul,
    Real.norm_eq_abs, zero_sub, abs_neg]
  exact mul_le_mul_of_nonneg_right habs_lt.le (abs_nonneg y)

/-- The Hilbert subdifferential of `example45Obj` at `x : ℝ` is the singleton `{2 * x}`. -/
theorem hilbertSubdiff_example45Obj (x : ℝ) :
    hilbertSubdiff example45Obj x = {2 * x} :=
  example45Obj_def ▸ hilbertSubdiff_sq x

/-- For every `x : ℝ`, `2 * x` belongs to `hilbertSubdiff example45Obj x`. -/
theorem mem_hilbertSubdiff_example45Obj (x : ℝ) :
    2 * x ∈ hilbertSubdiff example45Obj x := by
  rw [hilbertSubdiff_example45Obj]
  exact mem_singleton _

/-- Characterization of global-minimizer stationarity for `example45Obj`:
`0 ∈ hilbertSubdiff example45Obj x ↔ x = 0`. -/
@[grind =]
theorem zero_mem_hilbertSubdiff_example45Obj_iff {x : ℝ} :
    (0 : ℝ) ∈ hilbertSubdiff example45Obj x ↔ x = 0 := by
  rw [hilbertSubdiff_example45Obj, mem_singleton_iff]
  constructor <;> intro h <;> linarith

/-- At any strictly positive point `x > 0`, the normalized negative subgradient direction of
`example45Obj` with subgradient `2 * x` equals `-1`. -/
theorem subgradDirection_example45Obj_of_pos {x : ℝ} (hx : 0 < x) :
    subgradDirection example45Obj x (2 * x) = -1 := by
  have h0 : (0 : ℝ) ∉ hilbertSubdiff example45Obj x := by
    rw [zero_mem_hilbertSubdiff_example45Obj_iff]
    exact hx.ne'
  have hpos2 : 0 < 2 * x := by linarith
  rw [subgradDirection_of_zero_notMem h0, Real.norm_eq_abs, abs_of_pos hpos2, smul_eq_mul,
    inv_mul_cancel₀ hpos2.ne']

/-! ### Interval Constraint Family, String-Averaging Operator, and Constrained Minimum Set -/

/-- Singleton-indexed constraint family mapping the unique index in `Fin 1` to `Set.Icc 0 b`. -/
def example45Cfam (b : ℝ) : Fin 1 → Set ℝ :=
  fun _ ↦ Set.Icc 0 b

/-- Definitional equality for `example45Cfam`. -/
theorem example45Cfam_def (b : ℝ) : example45Cfam b = fun _ : Fin 1 ↦ Set.Icc 0 b :=
  rfl

@[simp, grind =]
theorem example45Cfam_apply (b : ℝ) (i : Fin 1) : example45Cfam b i = Set.Icc 0 b :=
  rfl

/-- Nonemptiness of `example45Cfam b i` whenever `0 ≤ b`. -/
theorem nonempty_example45Cfam {b : ℝ} (hb : 0 ≤ b) (i : Fin 1) :
    (example45Cfam b i).Nonempty := by
  rw [example45Cfam_apply]
  exact Set.nonempty_Icc.mpr hb

/-- Closedness of each constraint set `example45Cfam b i`. -/
theorem isClosed_example45Cfam (b : ℝ) (i : Fin 1) :
    IsClosed (example45Cfam b i) := by
  rw [example45Cfam_apply]
  exact isClosed_Icc

/-- Convexity of each constraint set `example45Cfam b i`. -/
theorem convex_example45Cfam (b : ℝ) (i : Fin 1) :
    Convex ℝ (example45Cfam b i) := by
  rw [example45Cfam_apply]
  exact convex_Icc 0 b

/-- The intersection `⋂ i, example45Cfam b i` equals `Set.Icc 0 b`. -/
theorem iInter_example45Cfam (b : ℝ) :
    (⋂ i, example45Cfam b i) = Set.Icc 0 b := by
  ext x
  simp

/-- Nonemptiness of the feasible intersection `⋂ i, example45Cfam b i` whenever `0 ≤ b`. -/
theorem nonempty_iInter_example45Cfam {b : ℝ} (hb : 0 ≤ b) :
    (⋂ i, example45Cfam b i).Nonempty := by
  rw [iInter_example45Cfam]
  exact Set.nonempty_Icc.mpr hb

/-- Bounded regularity of the singleton-indexed family `example45Cfam b`. -/
theorem isBoundedlyRegularFamily_example45Cfam (b : ℝ) :
    IsBoundedlyRegularFamily (example45Cfam b) :=
  isBoundedlyRegularFamily_of_unique (example45Cfam b)

/-- Whenever `0 ≤ b`, the constrained minimum set of `example45Obj` over `Set.Icc 0 b` is `{0}`. -/
theorem constrainedMinSet_example45Obj {b : ℝ} (hb : 0 ≤ b) :
    constrainedMinSet (Set.Icc 0 b) example45Obj = {0} := by
  ext x
  rw [mem_constrainedMinSet_iff, mem_singleton_iff]
  constructor
  · rintro ⟨_, hmin⟩
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 b := ⟨le_rfl, hb⟩
    have hle : x ^ 2 ≤ 0 := by simpa using hmin 0 h0_mem
    exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg x))
  · rintro rfl
    exact ⟨⟨le_rfl, hb⟩, fun y _ ↦ by simpa using sq_nonneg y⟩

/-- Whenever `0 ≤ b`, the constrained minimum set of `example45Obj` over `⋂ i, example45Cfam b i`
is `{0}`. -/
theorem constrainedMinSet_iInter_example45Cfam {b : ℝ} (hb : 0 ≤ b) :
    constrainedMinSet (⋂ i, example45Cfam b i) example45Obj = {0} := by
  rw [iInter_example45Cfam, constrainedMinSet_example45Obj hb]

/-- Constant DSAP index-string sequence selecting `parallelStringSet (Fin 1)` at every step. -/
def example45Omega : ℕ → Finset (List (Fin 1)) :=
  fun _ ↦ parallelStringSet (Fin 1)

/-- Definitional equality for `example45Omega`. -/
theorem example45Omega_def : example45Omega = fun _ ↦ parallelStringSet (Fin 1) :=
  rfl

@[simp, grind =]
theorem example45Omega_apply (k : ℕ) : example45Omega k = parallelStringSet (Fin 1) :=
  rfl

/-- Constant unit DSAP string-weight schedule assigning weight `1` to every string. -/
def example45Weight : ℕ → List (Fin 1) → ℝ :=
  fun _ _ ↦ 1

/-- Definitional equality for `example45Weight`. -/
theorem example45Weight_def : example45Weight = fun _ _ ↦ 1 :=
  rfl

@[simp, grind =]
theorem example45Weight_apply (k : ℕ) (t : List (Fin 1)) : example45Weight k t = 1 :=
  rfl

/-- At every step `k`, `example45Weight k` coincides with `uniformStringWeight` on
`parallelStringSet (Fin 1)`. -/
theorem example45Weight_eq_uniformStringWeight (k : ℕ) :
    example45Weight k = uniformStringWeight (parallelStringSet (Fin 1)) := by
  ext t
  simp

/-- Every pair `(example45Omega k, example45Weight k)` belongs to the uniform string-weight class
`boundedStringPairs (Fin 1) (1 / 2) 1`. -/
theorem example45Omega_mem_boundedStringPairs (k : ℕ) :
    (example45Omega k, example45Weight k) ∈ boundedStringPairs (Fin 1) (1 / 2) 1 := by
  rw [example45Omega_apply, example45Weight_eq_uniformStringWeight]
  exact parallelStringSet_mem_boundedStringPairs (by norm_num) le_rfl

/-- Whenever `0 ≤ b`, the DSAP operator associated with `example45Cfam b`, `example45Omega k`, and
`example45Weight k` reduces to interval clamping `max 0 (min b x)`. -/
theorem stringAvgProj_example45Cfam {b : ℝ} (hb : 0 ≤ b) (k : ℕ) (x : ℝ) :
    stringAvgProj (example45Cfam b) (example45Omega k) (example45Weight k) x =
      max 0 (min b x) := by
  rw [example45Omega_apply, example45Weight_eq_uniformStringWeight,
    stringAvgProj_parallelStringSet]
  simp [Metric.nearestPointProj_Icc hb]

/-! ### Unit-Length Dyadic Step-Size Schedule and Tail-Sum Vanishing -/

/-- Constant inner-loop count schedule `N_k = 1` for all outer steps `k : ℕ`. -/
def example45Nseq : ℕ → ℕ :=
  fun _ ↦ 1

/-- Definitional equality for `example45Nseq`. -/
theorem example45Nseq_def : example45Nseq = fun _ ↦ 1 :=
  rfl

@[simp, grind =]
theorem example45Nseq_apply (k : ℕ) : example45Nseq k = 1 :=
  rfl

/-- The schedule `example45Nseq` satisfies `1 ≤ example45Nseq k ≤ 1` for every `k : ℕ`. -/
theorem bounds_example45Nseq (k : ℕ) :
    1 ≤ example45Nseq k ∧ example45Nseq k ≤ 1 := by
  simp

/-- Dyadic step-size schedule `β_{k, n} = (2 : ℝ)⁻¹ ^ k`. -/
noncomputable def example45Beta : ℕ → ℕ → ℝ :=
  fun k _ ↦ (2 : ℝ)⁻¹ ^ k

/-- Definitional equality for `example45Beta`. -/
theorem example45Beta_def : example45Beta = fun k _ ↦ (2 : ℝ)⁻¹ ^ k :=
  rfl

@[simp, grind =]
theorem example45Beta_apply (k n : ℕ) : example45Beta k n = (2 : ℝ)⁻¹ ^ k :=
  rfl

/-- Every dyadic step size `example45Beta k n` lies in `(0, 1]`. -/
theorem bounds_example45Beta (k n : ℕ) :
    0 < example45Beta k n ∧ example45Beta k n ≤ 1 := by
  rw [example45Beta_apply]
  exact ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩

/-- At outer iteration `k`, the inner-loop step-size sum equals `(2 : ℝ)⁻¹ ^ k`. -/
theorem sum_range_example45Beta (k : ℕ) :
    ∑ n ∈ Finset.range (example45Nseq k), example45Beta k n = (2 : ℝ)⁻¹ ^ k := by
  simp

/-- At initial outer iteration `k = 0`, the inner-loop step-size sum equals `1`. -/
theorem sum_range_example45Beta_zero :
    ∑ n ∈ Finset.range (example45Nseq 0), example45Beta 0 n = 1 := by
  simp

/-- Summability of the outer step-size sums
`∑ n ∈ Finset.range (example45Nseq k), example45Beta k n`. -/
theorem summable_sum_example45Beta :
    Summable (fun k ↦ ∑ n ∈ Finset.range (example45Nseq k), example45Beta k n) := by
  simp_rw [sum_range_example45Beta]
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

/-- The total double step-size series
`∑' k, ∑ n ∈ Finset.range (example45Nseq k), example45Beta k n` equals `2`. -/
theorem tsum_sum_example45Beta :
    (∑' k, ∑ n ∈ Finset.range (example45Nseq k), example45Beta k n) = 2 := by
  simp_rw [sum_range_example45Beta]
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- Because `example45Nseq k = 1`, the inner tail sum over `Finset.Ico 1 (example45Nseq k)` is
empty, so `c₀ * ∑ n ∈ Finset.Ico 1 (example45Nseq k), example45Beta k n = 0` for all `k` and
`c₀`. -/
theorem example45_tailSum_eq_zero (k : ℕ) (c₀ : ℝ) :
    c₀ * ∑ n ∈ Finset.Ico 1 (example45Nseq k), example45Beta k n = 0 := by
  simp

/-! ### Explicit Superiorized DSAP Trajectory and Closed-Form Limit -/

/-- Explicit outer trajectory `y^k` on `[0, b]` initialized at `y₀` with dyadic negative unit
perturbations: `y^0 = y₀` and `y^{k+1} = max 0 (min b (y^k - 2⁻¹ ^ k))`. -/
noncomputable def example45Iter (b y₀ : ℝ) : ℕ → ℝ
  | 0 => y₀
  | k + 1 => max 0 (min b (example45Iter b y₀ k - (2 : ℝ)⁻¹ ^ k))

/-- Stepwise definitional equation for `example45Iter`. -/
theorem example45Iter_def (b y₀ : ℝ) :
    ∀ k : ℕ,
      example45Iter b y₀ k =
        match k with
        | 0 => y₀
        | m + 1 => max 0 (min b (example45Iter b y₀ m - (2 : ℝ)⁻¹ ^ m))
  | 0 => rfl
  | _ + 1 => rfl

@[simp, grind =]
theorem example45Iter_zero (b y₀ : ℝ) : example45Iter b y₀ 0 = y₀ :=
  rfl

@[simp, grind =]
theorem example45Iter_succ (b y₀ : ℝ) (k : ℕ) :
    example45Iter b y₀ (k + 1) = max 0 (min b (example45Iter b y₀ k - (2 : ℝ)⁻¹ ^ k)) :=
  rfl

/-- Inner-loop sequence `y^{k, n}` associated with `example45Iter b y₀`, initialized at
`example45Iter b y₀ k` and stepping by `-(2 : ℝ)⁻¹ ^ k`. -/
noncomputable def example45Inner (b y₀ : ℝ) (k : ℕ) : ℕ → ℝ
  | 0 => example45Iter b y₀ k
  | n + 1 => example45Inner b y₀ k n - (2 : ℝ)⁻¹ ^ k

/-- Stepwise definitional equation for `example45Inner`. -/
theorem example45Inner_def (b y₀ : ℝ) (k : ℕ) :
    ∀ n : ℕ,
      example45Inner b y₀ k n =
        match n with
        | 0 => example45Iter b y₀ k
        | m + 1 => example45Inner b y₀ k m - (2 : ℝ)⁻¹ ^ k
  | 0 => rfl
  | _ + 1 => rfl

@[simp, grind =]
theorem example45Inner_zero (b y₀ : ℝ) (k : ℕ) :
    example45Inner b y₀ k 0 = example45Iter b y₀ k :=
  rfl

@[simp, grind =]
theorem example45Inner_succ (b y₀ : ℝ) (k n : ℕ) :
    example45Inner b y₀ k (n + 1) = example45Inner b y₀ k n - (2 : ℝ)⁻¹ ^ k :=
  rfl

/-- Subgradient sequence `s^{k, n} = 2 * example45Inner b y₀ k n` along `example45Inner b y₀`. -/
noncomputable def example45Subgrad (b y₀ : ℝ) (k n : ℕ) : ℝ :=
  2 * example45Inner b y₀ k n

/-- Definitional equality for `example45Subgrad`. -/
theorem example45Subgrad_def (b y₀ : ℝ) :
    example45Subgrad b y₀ = fun k n ↦ 2 * example45Inner b y₀ k n :=
  rfl

@[simp, grind =]
theorem example45Subgrad_apply (b y₀ : ℝ) (k n : ℕ) :
    example45Subgrad b y₀ k n = 2 * example45Inner b y₀ k n :=
  rfl

/-- At the initial inner-loop index `n = 0`, `example45Subgrad b y₀ k 0` equals
`2 * example45Iter b y₀ k`. -/
theorem example45Subgrad_zero (b y₀ : ℝ) (k : ℕ) :
    example45Subgrad b y₀ k 0 = 2 * example45Iter b y₀ k :=
  rfl

/-- Normalized negative subgradient direction sequence `v^{k, n}` along `example45Inner b y₀` and
`example45Subgrad b y₀`. -/
noncomputable def example45Dir (b y₀ : ℝ) (k n : ℕ) : ℝ :=
  subgradDirection example45Obj (example45Inner b y₀ k n) (example45Subgrad b y₀ k n)

/-- Definitional equality for `example45Dir`. -/
theorem example45Dir_def (b y₀ : ℝ) :
    example45Dir b y₀ = fun k n ↦
      subgradDirection example45Obj (example45Inner b y₀ k n) (example45Subgrad b y₀ k n) :=
  rfl

@[simp, grind =]
theorem example45Dir_apply (b y₀ : ℝ) (k n : ℕ) :
    example45Dir b y₀ k n =
      subgradDirection example45Obj (example45Inner b y₀ k n) (example45Subgrad b y₀ k n) :=
  rfl

/-- Whenever `0 < example45Iter b y₀ k`, the active inner-loop direction `example45Dir b y₀ k 0`
equals `-1`. -/
theorem example45Dir_zero_of_pos {b y₀ : ℝ} {k : ℕ} (hk : 0 < example45Iter b y₀ k) :
    example45Dir b y₀ k 0 = -1 := by
  rw [example45Dir_apply, example45Subgrad_apply, example45Inner_zero]
  exact subgradDirection_example45Obj_of_pos hk

/-- Whenever every iterate `example45Iter b y₀ k` is strictly positive, the tuple
`(example45Inner b y₀, example45Subgrad b y₀, example45Dir b y₀, example45Iter b y₀)` forms a
valid `IsSuperiorizedDSAP` trajectory with objective `example45Obj`, constraint family
`example45Cfam b`, inner-loop bound `1`, counts `example45Nseq`, and step sizes `example45Beta`. -/
theorem isSuperiorizedDSAP_example45_of_pos {b y₀ : ℝ}
    (hpos : ∀ k, 0 < example45Iter b y₀ k) :
    IsSuperiorizedDSAP example45Obj (example45Cfam b) example45Omega example45Weight 1
      example45Nseq example45Beta (example45Inner b y₀) (example45Subgrad b y₀)
      (example45Dir b y₀) (example45Iter b y₀) := by
  have hb : 0 ≤ b := by
    by_contra hlt
    push Not at hlt
    have h1 := hpos 1
    rw [example45Iter_succ, min_le_iff.mpr (Or.inl hlt.le) |> max_eq_left] at h1
    exact lt_irrefl 0 h1
  rw [isSuperiorizedDSAP_iff, isSuperiorizedProcess_iff]
  refine ⟨bounds_example45Nseq, fun k n _ ↦ bounds_example45Beta k n, summable_sum_example45Beta,
    fun k ↦ rfl, fun k n _ ↦ mem_hilbertSubdiff_example45Obj _, fun k n _ ↦ rfl, ?_, ?_⟩
  · intro k n hn
    rw [example45Nseq_apply, Nat.lt_one_iff] at hn
    subst hn
    rw [example45Inner_succ, example45Inner_zero, example45Beta_apply,
      example45Dir_zero_of_pos (hpos k), smul_eq_mul, mul_neg_one, sub_eq_add_neg]
  · intro k
    rw [example45Nseq_apply, stringAvgProj_example45Cfam hb]
    rfl

private lemma sum_Ico_one_succ_inv_two_pow (k : ℕ) :
    ∑ l ∈ Finset.Ico 1 (k + 1), (2 : ℝ)⁻¹ ^ l = 1 - (2 : ℝ)⁻¹ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Ico_succ_top (Nat.succ_le_succ (Nat.zero_le k)), ih, pow_succ]
    ring

/-- Closed-form trajectory formula: whenever `1 ≤ b` and `b + 1 ≤ y₀`, every iterate `k ≥ 1`
satisfies `example45Iter b y₀ k = b - ∑ l ∈ Finset.Ico 1 k, (2 : ℝ)⁻¹ ^ l`. -/
theorem example45Iter_eq_sub_sum {b y₀ : ℝ} (hb : 1 ≤ b) (hy₀ : b + 1 ≤ y₀) :
    ∀ k ≥ 1, example45Iter b y₀ k = b - ∑ l ∈ Finset.Ico 1 k, (2 : ℝ)⁻¹ ^ l := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    simp only [Nat.zero_add, example45Iter_succ, example45Iter_zero, pow_zero, Finset.Ico_self,
      Finset.sum_empty, sub_zero]
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    have ih_m := ih hm1
    calc example45Iter b y₀ (m + 1 + 1)
        = max 0 (min b (example45Iter b y₀ (m + 1) - (2 : ℝ)⁻¹ ^ (m + 1))) :=
          example45Iter_succ b y₀ (m + 1)
      _ = max 0 (min b (b - ∑ l ∈ Finset.Ico 1 (m + 1 + 1), (2 : ℝ)⁻¹ ^ l)) := by
          rw [ih_m, Finset.sum_Ico_succ_top hm1, sub_sub]
      _ = b - ∑ l ∈ Finset.Ico 1 (m + 1 + 1), (2 : ℝ)⁻¹ ^ l := by
          have hsum := sum_Ico_one_succ_inv_two_pow (m + 1)
          have hpow_pos : 0 < (2 : ℝ)⁻¹ ^ (m + 1) := by positivity
          have hpow_le : (2 : ℝ)⁻¹ ^ (m + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          rw [min_eq_right (by linarith), max_eq_right (by linarith)]

/-- Whenever `1 ≤ b` and `b + 1 ≤ y₀`, every iterate `example45Iter b y₀ k` is strictly positive. -/
theorem example45Iter_pos {b y₀ : ℝ} (hb : 1 ≤ b) (hy₀ : b + 1 ≤ y₀) (k : ℕ) :
    0 < example45Iter b y₀ k := by
  cases k with
  | zero =>
    rw [example45Iter_zero]
    linarith
  | succ m =>
    rw [example45Iter_eq_sub_sum hb hy₀ (m + 1) (Nat.succ_le_succ (Nat.zero_le m)),
      sum_Ico_one_succ_inv_two_pow]
    have hpow_pos : 0 < (2 : ℝ)⁻¹ ^ m := by positivity
    linarith

/-- Whenever `1 ≤ b` and `b + 1 ≤ y₀`, `(example45Inner b y₀, example45Subgrad b y₀,
example45Dir b y₀, example45Iter b y₀)` is a valid `IsSuperiorizedDSAP` trajectory. -/
theorem isSuperiorizedDSAP_example45 {b y₀ : ℝ} (hb : 1 ≤ b) (hy₀ : b + 1 ≤ y₀) :
    IsSuperiorizedDSAP example45Obj (example45Cfam b) example45Omega example45Weight 1
      example45Nseq example45Beta (example45Inner b y₀) (example45Subgrad b y₀)
      (example45Dir b y₀) (example45Iter b y₀) :=
  isSuperiorizedDSAP_example45_of_pos (example45Iter_pos hb hy₀)

/-- Whenever `1 ≤ b` and `b + 1 ≤ y₀`, `example45Iter b y₀` converges to `b - 1` as `k → ∞`. -/
theorem tendsto_example45Iter {b y₀ : ℝ} (hb : 1 ≤ b) (hy₀ : b + 1 ≤ y₀) :
    Filter.Tendsto (example45Iter b y₀) Filter.atTop (nhds (b - 1)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have heq :
      (fun k : ℕ ↦ example45Iter b y₀ (k + 1)) = fun k : ℕ ↦ (b - 1) + (2 : ℝ)⁻¹ ^ k := by
    ext k
    rw [example45Iter_eq_sub_sum hb hy₀ (k + 1) (Nat.succ_le_succ (Nat.zero_le k)),
      sum_Ico_one_succ_inv_two_pow]
    ring
  rw [heq]
  have hzero : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using tendsto_const_nhds.add hzero

/-! ### Counterexample Regimes on `[0, 10]` and `[0, 3 * 2⁻¹]` -/

private lemma infDist_singleton_zero (c : ℝ) :
    Metric.infDist c ({0} : Set ℝ) = |c| := by
  rw [Metric.infDist_singleton, Real.dist_eq, sub_zero]

/-- On `[0, 10]` with reference point `8` and target `{0}`, the total step-size series `2` is
strictly smaller than `Metric.infDist 8 {0} = 8`. -/
theorem tsum_example45Beta_lt_infDist_eight :
    (∑' k, ∑ n ∈ Finset.range (example45Nseq k), example45Beta k n) <
      Metric.infDist (8 : ℝ) ({0} : Set ℝ) := by
  rw [tsum_sum_example45Beta, infDist_singleton_zero]
  norm_num

/-- On `[0, 10]` with reference point `8` and target `{0}`, the initialization lower-bound
threshold `(d(8, {0}) * (∑' k, ∑ n, β_{k,n})⁻¹ - 1) * ∑ n, β_{0,n}` equals `3`. -/
theorem example45_threshold_eight :
    (Metric.infDist (8 : ℝ) ({0} : Set ℝ) *
        (∑' k, ∑ n ∈ Finset.range (example45Nseq k), example45Beta k n)⁻¹ - 1) *
      ∑ n ∈ Finset.range (example45Nseq 0), example45Beta 0 n = 3 := by
  rw [infDist_singleton_zero, tsum_sum_example45Beta, sum_range_example45Beta_zero]
  norm_num

/-- **First counterexample regime** (`C = [0, 10]`, `ĉ = 8`, `D = C_min = {0}`, `y₀ ≥ 13`):
both the strict step-size distance gap `∑' k, ∑ n, β_{k, n} < d(8, {0})` (`2 < 8`) and the
necessary initialization condition `3 ≤ ‖y₀ - 8‖` hold, yet the superiorized DSAP trajectory
satisfies `y^k = 10 - ∑_{l=1}^{k-1} 2⁻¹ ^ l` for all `k ≥ 1` and converges to `9 ∉ {0}`, showing
that the necessary initialization condition is not sufficient for convergence to `C_min`. -/
theorem example45_part1 {y₀ : ℝ} (hy₀ : 13 ≤ y₀) :
    Metric.infDist (8 : ℝ) ({0} : Set ℝ) = 8 ∧
      (∑' k, ∑ n ∈ Finset.range (example45Nseq k), example45Beta k n) <
        Metric.infDist (8 : ℝ) ({0} : Set ℝ) ∧
      (Metric.infDist (8 : ℝ) ({0} : Set ℝ) *
          (∑' k, ∑ n ∈ Finset.range (example45Nseq k), example45Beta k n)⁻¹ - 1) *
        ∑ n ∈ Finset.range (example45Nseq 0), example45Beta 0 n = 3 ∧
      3 ≤ ‖y₀ - 8‖ ∧
      IsSuperiorizedDSAP example45Obj (example45Cfam 10) example45Omega example45Weight 1
        example45Nseq example45Beta (example45Inner 10 y₀) (example45Subgrad 10 y₀)
        (example45Dir 10 y₀) (example45Iter 10 y₀) ∧
      (∀ k ≥ 1, example45Iter 10 y₀ k = 10 - ∑ l ∈ Finset.Ico 1 k, (2 : ℝ)⁻¹ ^ l) ∧
      Filter.Tendsto (example45Iter 10 y₀) Filter.atTop (nhds 9) ∧
      (9 : ℝ) ∉ ({0} : Set ℝ) := by
  have hb : (1 : ℝ) ≤ 10 := by norm_num
  have hy₀' : (10 : ℝ) + 1 ≤ y₀ := by linarith
  refine ⟨?_, tsum_example45Beta_lt_infDist_eight, example45_threshold_eight, ?_,
    isSuperiorizedDSAP_example45 hb hy₀', example45Iter_eq_sub_sum hb hy₀', ?_, by norm_num⟩
  · rw [infDist_singleton_zero]
    norm_num
  · rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  · have hlim : (10 : ℝ) - 1 = 9 := by norm_num
    exact hlim ▸ tendsto_example45Iter hb hy₀'

/-- The limit `9` of `example45Iter 10 y₀` (`y₀ ≥ 13`) does not belong to
`constrainedMinSet (Set.Icc 0 10) example45Obj`. -/
theorem notMem_constrainedMinSet_example45_ten :
    (9 : ℝ) ∉ constrainedMinSet (Set.Icc 0 10) example45Obj := by
  rw [constrainedMinSet_example45Obj (by norm_num)]
  norm_num

/-- On `[0, 3 * 2⁻¹]` with reference point `1` and target `{0}`, the strict step-size distance gap
`∑' k, ∑ n, β_{k, n} < d(1, {0})` fails (`¬ (2 < 1)`). -/
theorem not_tsum_example45Beta_lt_infDist_one :
    ¬ ((∑' k, ∑ n ∈ Finset.range (example45Nseq k), example45Beta k n) <
      Metric.infDist (1 : ℝ) ({0} : Set ℝ)) := by
  rw [tsum_sum_example45Beta, infDist_singleton_zero]
  norm_num

/-- On `[0, 3 * 2⁻¹]` with reference point `1` and target `{0}`, the initialization lower-bound
expression `(d(1, {0}) * (∑' k, ∑ n, β_{k,n})⁻¹ - 1) * ∑ n, β_{0,n}` evaluates to `-(2 : ℝ)⁻¹`. -/
theorem example45_threshold_one :
    (Metric.infDist (1 : ℝ) ({0} : Set ℝ) *
        (∑' k, ∑ n ∈ Finset.range (example45Nseq k), example45Beta k n)⁻¹ - 1) *
      ∑ n ∈ Finset.range (example45Nseq 0), example45Beta 0 n = -(2 : ℝ)⁻¹ := by
  rw [infDist_singleton_zero, tsum_sum_example45Beta, sum_range_example45Beta_zero]
  norm_num

/-- On `[0, 3 * 2⁻¹]` with reference point `1` and target `{0}`, the initialization lower-bound
inequality holds trivially for every initial point `y₀ : ℝ` because its left-hand side is
`-(2 : ℝ)⁻¹ ≤ 0 ≤ ‖y₀ - 1‖`. -/
theorem example45_threshold_one_le_norm (y₀ : ℝ) :
    (Metric.infDist (1 : ℝ) ({0} : Set ℝ) *
        (∑' k, ∑ n ∈ Finset.range (example45Nseq k), example45Beta k n)⁻¹ - 1) *
      ∑ n ∈ Finset.range (example45Nseq 0), example45Beta 0 n ≤ ‖y₀ - 1‖ := by
  rw [example45_threshold_one]
  linarith [norm_nonneg (y₀ - 1)]

/-- **Second counterexample regime** (`C = [0, 3 * 2⁻¹]`, `ĉ = 1`, `D = C_min = {0}`, `y₀ ≥ 13`):
the strict step-size distance gap fails (`¬ (2 < d(1, {0}))`), the initialization lower bound holds
trivially (`-2⁻¹ ≤ ‖y₀ - 1‖`), and the superiorized DSAP trajectory satisfies
`y^k = 3 * 2⁻¹ - ∑_{l=1}^{k-1} 2⁻¹ ^ l` for all `k ≥ 1` and converges to `2⁻¹ ∉ {0}`. -/
theorem example45_part2 {y₀ : ℝ} (hy₀ : 13 ≤ y₀) :
    ¬ ((∑' k, ∑ n ∈ Finset.range (example45Nseq k), example45Beta k n) <
        Metric.infDist (1 : ℝ) ({0} : Set ℝ)) ∧
      (Metric.infDist (1 : ℝ) ({0} : Set ℝ) *
          (∑' k, ∑ n ∈ Finset.range (example45Nseq k), example45Beta k n)⁻¹ - 1) *
        ∑ n ∈ Finset.range (example45Nseq 0), example45Beta 0 n ≤ ‖y₀ - 1‖ ∧
      IsSuperiorizedDSAP example45Obj (example45Cfam (3 * 2⁻¹)) example45Omega example45Weight 1
        example45Nseq example45Beta (example45Inner (3 * 2⁻¹) y₀)
        (example45Subgrad (3 * 2⁻¹) y₀) (example45Dir (3 * 2⁻¹) y₀)
        (example45Iter (3 * 2⁻¹) y₀) ∧
      (∀ k ≥ 1, example45Iter (3 * 2⁻¹) y₀ k = 3 * 2⁻¹ - ∑ l ∈ Finset.Ico 1 k, (2 : ℝ)⁻¹ ^ l) ∧
      Filter.Tendsto (example45Iter (3 * 2⁻¹) y₀) Filter.atTop (nhds (2⁻¹)) ∧
      (2⁻¹ : ℝ) ∉ ({0} : Set ℝ) := by
  have hb : (1 : ℝ) ≤ 3 * 2⁻¹ := by norm_num
  have hy₀' : 3 * 2⁻¹ + 1 ≤ y₀ := by linarith
  have hlim : (3 : ℝ) * 2⁻¹ - 1 = 2⁻¹ := by norm_num
  refine ⟨not_tsum_example45Beta_lt_infDist_one, example45_threshold_one_le_norm y₀,
    isSuperiorizedDSAP_example45 hb hy₀', example45Iter_eq_sub_sum hb hy₀', ?_, by norm_num⟩
  have htd := tendsto_example45Iter hb hy₀'
  rwa [hlim] at htd

/-- The limit `2⁻¹` of `example45Iter (3 * 2⁻¹) y₀` (`y₀ ≥ 13`) does not belong to
`constrainedMinSet (Set.Icc 0 (3 * 2⁻¹)) example45Obj`. -/
theorem notMem_constrainedMinSet_example45_three_halves :
    (2⁻¹ : ℝ) ∉ constrainedMinSet (Set.Icc 0 (3 * 2⁻¹)) example45Obj := by
  rw [constrainedMinSet_example45Obj (by norm_num)]
  norm_num

end Papers.arxiv_2502_03867
