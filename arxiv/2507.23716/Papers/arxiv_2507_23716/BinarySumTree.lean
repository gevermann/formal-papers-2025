module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avatar Tulsi, "Sandwich test for Quantum
   Phase Estimation", arXiv:2507.23716, https://arxiv.org/abs/2507.23716. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2507_23716.SandwichTest

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random Binary Sum Trees, Telescoping Phase Recursion, and Runtime Complexity

This module formalizes the binary sum tree construction, recursive phase recovery, and total
runtime complexity analysis from Section II (`main.tex:140-192`) and Section III (`main.tex:198`)
of Avatar Tulsi, *"Sandwich test for Quantum Phase Estimation"* (`arXiv:2507.23716`).

## Main definitions

* `Papers.arxiv_2507_23716.BinarySumTree`: a binary sum tree with root `k`, split ratio bound
  `0 < x_min ≤ 1/2`, and per-node split ratios `x_h^p ∈ [x_min, 1/2]`, `y_h^p = 1 - x_h^p`
  (sharp form of Eqs. `xy1`, `xybounds`, `main.tex:146-150`).
* `Papers.arxiv_2507_23716.BinarySumTree.nodeVal`: recursive node values
  `k̂_{h+1}^{2p} = ⌈x_h^p k̂_h^p⌉`, `k̂_{h+1}^{2p+1} = ⌊y_h^p k̂_h^p⌋`
  (Eq. `nodevalues`, `main.tex:154`).
* `Papers.arxiv_2507_23716.BinarySumTree.hMax`: the minimum height `h_max` at which every node
  has value `0` or `1` (`main.tex:156`).
* `Papers.arxiv_2507_23716.BinarySumTree.ntNodes`: the finite set of non-trivial internal nodes
  `(h, p)` with `h < h_max`, `p < 2^h`, and `2 ≤ k̂_h^p` (`main.tex:173`).
* `Papers.arxiv_2507_23716.BinarySumTree.treeConst`: the explicit concavity constant
  `C_tree(x_min) = (√c₀ + √(1 - c₀) - 1)⁻¹` where `c₀ = min(x_min, 1/3)`.

## Main results

* `Papers.arxiv_2507_23716.BinarySumTree.sum_nodeVal_eq_root`: level sum conservation
  `∑_p k̂_h^p = k` (`main.tex:173, 177`).
* `Papers.arxiv_2507_23716.BinarySumTree.hMax_ge_log_div_log_two` and
  `Papers.arxiv_2507_23716.BinarySumTree.hMax_le_log_bound`: `h_max = Θ(ln k)` (`main.tex:156`).
* `Papers.arxiv_2507_23716.BinarySumTree.nontrivialCount_level_le` and
  `Papers.arxiv_2507_23716.BinarySumTree.card_ntNodes_eq`: at each height `N_h ≤ k / 2`, and
  the total number of non-trivial nodes in the tree is `k - 1` (`main.tex:173`).
* `Papers.arxiv_2507_23716.BinarySumTree.theta_root_eq_telescoping`: exact telescoping phase
  relation `θ(k) = k θ(1) - ∑_{(h,p) ∈ NT} (ω_h^p - φ_h^p)` (sharp sign-repaired Eq. `doublesum`,
  `main.tex:164-171`).
* `Papers.arxiv_2507_23716.BinarySumTree.sum_sqrt_ntNodes_le`:
  `∑_{v ∈ NT} √k̂_v ≤ C_tree(x_min) * (k - √k)` (the Cauchy-Schwarz-optimal `q = 1/2` key bound
  sharply repairing the `q ≥ 1` variance/runtime argument in `main.tex:175-186`).
* `Papers.arxiv_2507_23716.sandwichTest_variance_and_runtime`: end-to-end variance `≤ ε²` and
  total `U`-application complexity `T_tot = O(k² ε⁻² s_min⁻⁶)` (`main.tex:189`).
* `Papers.arxiv_2507_23716.BinarySumTree.truncated_runtime_and_measurements_le`: for leaf
  threshold `k' ≥ 1` (`main.tex:198`), total `U`-applications scale as `O((k² / k') ε⁻² s_min⁻⁶)`
  (a `Θ(k')` reduction), while total projective measurements scale as
  `O((k² / k'²) ε⁻² s_min⁻⁶)` (a `Θ(k'²)` reduction).
-/

public section

namespace Papers.arxiv_2507_23716

open MeasureTheory ProbabilityTheory

/-! ### Binary Sum Tree Definition and Exact Arithmetic Invariants -/

/-- A binary sum tree with root integer `k = root` and per-node split ratios
`x_h^p ∈ [x_min, 1 / 2]` and `y_h^p = 1 - x_h^p ∈ [1 / 2, 1 - x_min]` (`main.tex:144-155`,
sharp form of Eqs. `xy1`, `xybounds`, `nodevalues`). -/
@[ext]
structure BinarySumTree where
  /-- The root integer `k = k̂_0^1`. -/
  root : ℕ
  /-- Lower bound `x_min ∈ (0, 1 / 2]` on every split ratio `x_h^p`. -/
  xmin : ℝ
  /-- Positivity `0 < x_min`. -/
  hxmin_pos : 0 < xmin
  /-- Ordering `x_min ≤ 1 / 2`. -/
  hxmin_le : xmin ≤ 1 / 2
  /-- Left split ratio `x_h^p` at height `h` and 0-based position `p`. -/
  splitX : ℕ → ℕ → ℝ
  /-- Lower bound `x_min ≤ x_h^p`. -/
  hx_lo : ∀ h p, xmin ≤ splitX h p
  /-- Upper bound `x_h^p ≤ 1 / 2` (equivalently `x_h^p ≤ 1 - x_h^p = y_h^p`). -/
  hx_hi : ∀ h p, splitX h p ≤ 1 / 2

namespace BinarySumTree

/-- Right split ratio `y_h^p = 1 - x_h^p` (`main.tex:146`, Eq. `xy1`). -/
def splitY (T : BinarySumTree) (h p : ℕ) : ℝ :=
  1 - T.splitX h p

/-- Upper bound `y_max = 1 - x_min` on the right split ratios (`main.tex:150`, Eq. `xybounds`). -/
def ymax (T : BinarySumTree) : ℝ :=
  1 - T.xmin

/-- Explicit identity `T.ymax = 1 - T.xmin`. -/
theorem ymax_eq (T : BinarySumTree) : T.ymax = 1 - T.xmin := by
  rfl

/-- Split-ratio conservation `x_h^p + y_h^p = 1` (`main.tex:146`, Eq. `xy1`). -/
theorem splitX_add_splitY (T : BinarySumTree) (h p : ℕ) :
    T.splitX h p + T.splitY h p = 1 := by
  simp only [splitY]; ring

/-- Split-ratio bounds `0 < x_min ≤ x_h^p ≤ y_h^p ≤ y_max < 1` (sharp form of
Eq. `xybounds`, `main.tex:150`). -/
theorem split_bounds (T : BinarySumTree) (h p : ℕ) :
    0 < T.xmin ∧ T.xmin ≤ T.splitX h p ∧ T.splitX h p ≤ T.splitY h p ∧
      T.splitY h p ≤ T.ymax ∧ T.ymax < 1 := by
  refine ⟨T.hxmin_pos, T.hx_lo h p, ?_, ?_, ?_⟩
  · simp only [splitY]; linarith [T.hx_hi h p]
  · simp only [splitY, ymax]; linarith [T.hx_lo h p]
  · simp only [ymax]; linarith [T.hxmin_pos]

/-- Exact ceiling-plus-floor conservation: for any `n : ℕ` and `x ∈ [0, 1]`,
`⌈x n⌉₊ + ⌊(1 - x) n⌋₊ = n`. -/
theorem ceil_add_floor_compl (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Nat.ceil (x * (n : ℝ)) + Nat.floor ((1 - x) * (n : ℝ)) = n := by
  set c : ℕ := Nat.ceil (x * (n : ℝ))
  have hc_le : c ≤ n := Nat.ceil_le.mpr (by nlinarith)
  have hfloor : Nat.floor ((1 - x) * (n : ℝ)) = n - c := by
    rw [Nat.floor_eq_iff (by nlinarith : 0 ≤ (1 - x) * (n : ℝ))]
    have hsub : ((n - c : ℕ) : ℝ) = (n : ℝ) - (c : ℝ) := Nat.cast_sub hc_le
    rw [hsub]
    constructor
    · have hle : x * (n : ℝ) ≤ (c : ℝ) := Nat.le_ceil _
      linarith
    · by_cases hc0 : c = 0
      · have hx0' : x * (n : ℝ) ≤ 0 := by
          have := Nat.le_ceil (x * (n : ℝ))
          simpa [c, hc0] using this
        have hxeq : x * (n : ℝ) = 0 := le_antisymm hx0' (by positivity)
        simp only [hc0, Nat.cast_zero, sub_zero]
        linarith
      · have hpos : 0 < c := Nat.pos_of_ne_zero hc0
        have hlt : ((c - 1 : ℕ) : ℝ) < x * (n : ℝ) := by
          by_contra hge
          push Not at hge
          have hle : c ≤ c - 1 := Nat.ceil_le.mpr hge
          omega
        rw [Nat.cast_sub (Nat.succ_le_of_lt hpos), Nat.cast_one] at hlt
        linarith
  omega

/-- Recursive node values `k̂_h^p` of a binary sum tree (`main.tex:154`, Eq. `nodevalues`):
`k̂_0^0 = k`, `k̂_{h+1}^{2p} = ⌈x_h^p k̂_h^p⌉₊`, and `k̂_{h+1}^{2p+1} = ⌊y_h^p k̂_h^p⌋₊`. -/
noncomputable def nodeVal (T : BinarySumTree) : ℕ → ℕ → ℕ
  | 0, 0 => T.root
  | 0, _ + 1 => 0
  | h + 1, q =>
    if q % 2 = 0 then
      Nat.ceil (T.splitX h (q / 2) * (T.nodeVal h (q / 2) : ℝ))
    else
      Nat.floor (T.splitY h (q / 2) * (T.nodeVal h (q / 2) : ℝ))

/-- Root value `k̂_0^0 = k`. -/
@[simp]
theorem nodeVal_zero_zero (T : BinarySumTree) : T.nodeVal 0 0 = T.root := by
  simp [nodeVal]

/-- Off-root entries at height `0` vanish: `k̂_0^{m+1} = 0`. -/
@[simp]
theorem nodeVal_zero_succ (T : BinarySumTree) (m : ℕ) : T.nodeVal 0 (m + 1) = 0 := by
  rfl

/-- Left child formula `k̂_{h+1}^{2p} = ⌈x_h^p k̂_h^p⌉₊` (`main.tex:154`). -/
theorem nodeVal_left (T : BinarySumTree) (h p : ℕ) :
    T.nodeVal (h + 1) (2 * p) = Nat.ceil (T.splitX h p * (T.nodeVal h p : ℝ)) := by
  simp [nodeVal]

/-- Right child formula `k̂_{h+1}^{2p+1} = ⌊y_h^p k̂_h^p⌋₊` (`main.tex:154`). -/
theorem nodeVal_right (T : BinarySumTree) (h p : ℕ) :
    T.nodeVal (h + 1) (2 * p + 1) = Nat.floor (T.splitY h p * (T.nodeVal h p : ℝ)) := by
  have hdiv : (2 * p + 1) / 2 = p := by omega
  simp [nodeVal, hdiv]

/-- Exact parent-child sum identity: `k̂_{h+1}^{2p} + k̂_{h+1}^{2p+1} = k̂_h^p`. -/
theorem nodeVal_children_sum (T : BinarySumTree) (h p : ℕ) :
    T.nodeVal (h + 1) (2 * p) + T.nodeVal (h + 1) (2 * p + 1) = T.nodeVal h p := by
  rw [nodeVal_left, nodeVal_right, splitY]
  have hb := T.split_bounds h p
  exact ceil_add_floor_compl (T.nodeVal h p) (by linarith) (by linarith [T.hx_hi h p])

/-- Helper: splitting a sum over `range (2 * m)` into even and odd indices. -/
private theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ q ∈ Finset.range (2 * m), f q = ∑ p ∈ Finset.range m, (f (2 * p) + f (2 * p + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      add_assoc]

/-- Exact level sum conservation (`main.tex:173, 177-178`):
at every height `h`, `∑_{p < 2^h} k̂_h^p = k`. -/
theorem sum_nodeVal_eq_root (T : BinarySumTree) (h : ℕ) :
    ∑ p ∈ Finset.range (2 ^ h), T.nodeVal h p = T.root := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ', sum_range_two_mul]
    simp_rw [nodeVal_children_sum]
    exact ih

/-- A node of value `0` has both children equal to `0`. -/
theorem nodeVal_children_of_eq_zero (T : BinarySumTree) {h p : ℕ} (h0 : T.nodeVal h p = 0) :
    T.nodeVal (h + 1) (2 * p) = 0 ∧ T.nodeVal (h + 1) (2 * p + 1) = 0 := by
  have hsum := T.nodeVal_children_sum h p
  omega

/-- A node of value `1` has left child `1` and right child `0` (`main.tex:156`). -/
theorem nodeVal_children_of_eq_one (T : BinarySumTree) {h p : ℕ} (h1 : T.nodeVal h p = 1) :
    T.nodeVal (h + 1) (2 * p) = 1 ∧ T.nodeVal (h + 1) (2 * p + 1) = 0 := by
  have hb := T.split_bounds h p
  have hleft : T.nodeVal (h + 1) (2 * p) = 1 := by
    rw [nodeVal_left, h1, Nat.cast_one, mul_one]
    have hgt : 0 < T.splitX h p := by linarith
    have hle : T.splitX h p ≤ 1 := by linarith [T.hx_hi h p]
    have h1' : 1 ≤ Nat.ceil (T.splitX h p) := Nat.one_le_iff_ne_zero.mpr (by
      intro hc
      have := Nat.le_ceil (T.splitX h p)
      rw [hc, Nat.cast_zero] at this
      linarith)
    have h2' : Nat.ceil (T.splitX h p) ≤ 1 := Nat.ceil_le.mpr (by simpa using hle)
    omega
  have hsum := T.nodeVal_children_sum h p
  exact ⟨hleft, by omega⟩

/-- Every child of a node with value `≤ 1` also has value `≤ 1`. -/
theorem nodeVal_child_le_one (T : BinarySumTree) {h p : ℕ} (hle : T.nodeVal h p ≤ 1) :
    T.nodeVal (h + 1) (2 * p) ≤ 1 ∧ T.nodeVal (h + 1) (2 * p + 1) ≤ 1 := by
  have hsum := T.nodeVal_children_sum h p
  omega

/-- Every non-trivial node (`2 ≤ k̂_h^p`) has two strictly positive children, both strictly smaller
than `k̂_h^p` (`main.tex:173`). -/
theorem nodeVal_children_pos_of_ge_two (T : BinarySumTree) {h p : ℕ} (h2 : 2 ≤ T.nodeVal h p) :
    1 ≤ T.nodeVal (h + 1) (2 * p) ∧ 1 ≤ T.nodeVal (h + 1) (2 * p + 1) ∧
      T.nodeVal (h + 1) (2 * p) < T.nodeVal h p ∧
      T.nodeVal (h + 1) (2 * p + 1) < T.nodeVal h p := by
  have hb := T.split_bounds h p
  have hn_pos : (0 : ℝ) < (T.nodeVal h p : ℝ) := by exact_mod_cast (by omega : 0 < T.nodeVal h p)
  have hn_ge2 : (2 : ℝ) ≤ (T.nodeVal h p : ℝ) := by exact_mod_cast h2
  have hleft_pos : 1 ≤ T.nodeVal (h + 1) (2 * p) := by
    rw [nodeVal_left]
    apply Nat.one_le_iff_ne_zero.mpr
    intro hc
    have := Nat.le_ceil (T.splitX h p * (T.nodeVal h p : ℝ))
    rw [hc, Nat.cast_zero] at this
    have hx_pos : 0 < T.splitX h p := by linarith
    nlinarith
  have hright_pos : 1 ≤ T.nodeVal (h + 1) (2 * p + 1) := by
    rw [nodeVal_right]
    apply Nat.le_floor
    have hy_ge : (1 / 2 : ℝ) ≤ T.splitY h p := by
      simp only [splitY]; linarith [T.hx_hi h p]
    rw [Nat.cast_one]
    nlinarith
  have hsum := T.nodeVal_children_sum h p
  exact ⟨hleft_pos, hright_pos, by omega, by omega⟩

/-- Lower-fraction constant `c₀(x_min) = min(x_min, 1 / 3) ∈ (0, 1 / 3]` guaranteeing that both
children of every non-trivial node (`n ≥ 2`) carry at least a `c₀` fraction of `n`. -/
noncomputable def minChildFrac (xmin : ℝ) : ℝ :=
  min xmin (1 / 3)

/-- Effective shrinkage factor `ρ(x_min) = max(1 - x_min, 2 / 3) = 1 - minChildFrac x_min < 1`
valid for all `n ≥ 2` (repairing the ceiling boundary at `n = 3` when `y_max < 2 / 3`,
`main.tex:156, 179`). -/
noncomputable def shrinkFactor (xmin : ℝ) : ℝ :=
  max (1 - xmin) (2 / 3)

/-- `shrinkFactor xmin = 1 - minChildFrac xmin`. -/
theorem shrinkFactor_eq_one_sub_minChildFrac (xmin : ℝ) :
    shrinkFactor xmin = 1 - minChildFrac xmin := by
  simp only [shrinkFactor, minChildFrac]
  by_cases h : xmin ≤ 1 / 3
  · rw [min_eq_left h, max_eq_left (by linarith)]
  · push Not at h
    rw [min_eq_right (le_of_lt h), max_eq_right (by linarith)]
    ring

/-- Sharp child lower and upper ratio bounds for every non-trivial node (`2 ≤ k̂_h^p`):
both children lie in `[c₀ · k̂_h^p, (1 - c₀) · k̂_h^p]`. -/
theorem nodeVal_children_ratio_bounds (T : BinarySumTree) {h p : ℕ} (h2 : 2 ≤ T.nodeVal h p) :
    minChildFrac T.xmin * (T.nodeVal h p : ℝ) ≤ (T.nodeVal (h + 1) (2 * p) : ℝ) ∧
      (T.nodeVal (h + 1) (2 * p) : ℝ) ≤ shrinkFactor T.xmin * (T.nodeVal h p : ℝ) ∧
      minChildFrac T.xmin * (T.nodeVal h p : ℝ) ≤ (T.nodeVal (h + 1) (2 * p + 1) : ℝ) ∧
      (T.nodeVal (h + 1) (2 * p + 1) : ℝ) ≤ shrinkFactor T.xmin * (T.nodeVal h p : ℝ) := by
  set n : ℕ := T.nodeVal h p
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hsum : (T.nodeVal (h + 1) (2 * p) : ℝ) + (T.nodeVal (h + 1) (2 * p + 1) : ℝ) = (n : ℝ) := by
    exact_mod_cast T.nodeVal_children_sum h p
  have hleft_lo : minChildFrac T.xmin * (n : ℝ) ≤ (T.nodeVal (h + 1) (2 * p) : ℝ) := by
    rw [nodeVal_left]
    have h1 : T.xmin * (n : ℝ) ≤ T.splitX h p * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (T.hx_lo h p) hn_nonneg
    have h2' : minChildFrac T.xmin * (n : ℝ) ≤ T.xmin * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hn_nonneg
    exact le_trans (le_trans h2' h1) (Nat.le_ceil _)
  have hleft_hi : (T.nodeVal (h + 1) (2 * p) : ℝ) ≤ shrinkFactor T.xmin * (n : ℝ) := by
    rw [nodeVal_left]
    have hhalf : T.splitX h p * (n : ℝ) ≤ (((n + 1) / 2 : ℕ) : ℝ) := by
      have hnat : n ≤ 2 * ((n + 1) / 2) := by omega
      have hcast : (n : ℝ) ≤ 2 * (((n + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hxh := T.hx_hi h p
      nlinarith
    have hceil_le : Nat.ceil (T.splitX h p * (n : ℝ)) ≤ (n + 1) / 2 := Nat.ceil_le.mpr hhalf
    have h32 : 3 * ((n + 1) / 2) ≤ 2 * n := by omega
    have h32r : (3 : ℝ) * (((n + 1) / 2 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast h32
    have hceil_r : (Nat.ceil (T.splitX h p * (n : ℝ)) : ℝ) ≤ (((n + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast hceil_le
    have h23 : (2 / 3 : ℝ) ≤ shrinkFactor T.xmin := le_max_right _ _
    nlinarith
  have hright_hi : (T.nodeVal (h + 1) (2 * p + 1) : ℝ) ≤ shrinkFactor T.xmin * (n : ℝ) := by
    rw [nodeVal_right]
    have hsb := T.split_bounds h p
    have hy_nonneg : 0 ≤ T.splitY h p * (n : ℝ) := by
      have : 0 ≤ T.splitY h p := by linarith [hsb.2.2.1]
      exact mul_nonneg this hn_nonneg
    have hfl : (Nat.floor (T.splitY h p * (n : ℝ)) : ℝ) ≤ T.splitY h p * (n : ℝ) :=
      Nat.floor_le hy_nonneg
    have hy_le : T.splitY h p ≤ shrinkFactor T.xmin :=
      le_trans hsb.2.2.2.1 (le_max_left _ _)
    nlinarith
  have hright_lo : minChildFrac T.xmin * (n : ℝ) ≤ (T.nodeVal (h + 1) (2 * p + 1) : ℝ) := by
    rw [shrinkFactor_eq_one_sub_minChildFrac] at hleft_hi
    linarith
  exact ⟨hleft_lo, hleft_hi, hright_lo, hright_hi⟩

/-! ### Height Bound `h_max = Θ(ln k)` (`main.tex:156`) -/

/-- Every node at height `h` with value `≥ 2` is bounded by `ρ(x_min)^h · k`. -/
theorem nodeVal_le_shrink_pow_of_ge_two (T : BinarySumTree) (h p : ℕ) (h2 : 2 ≤ T.nodeVal h p) :
    (T.nodeVal h p : ℝ) ≤ shrinkFactor T.xmin ^ h * (T.root : ℝ) := by
  induction h generalizing p with
  | zero =>
    cases p with
    | zero => simp
    | succ q => simp [nodeVal] at h2
  | succ h ih =>
    have hparent_ge2 : 2 ≤ T.nodeVal h (p / 2) := by
      by_contra hlt
      have hle : T.nodeVal h (p / 2) ≤ 1 := by omega
      have hch := T.nodeVal_child_le_one hle
      have hp : p = 2 * (p / 2) ∨ p = 2 * (p / 2) + 1 := by omega
      rcases hp with hp | hp
      · rw [hp] at h2; omega
      · rw [hp] at h2; omega
    have hih := ih (p / 2) hparent_ge2
    have hratio := T.nodeVal_children_ratio_bounds hparent_ge2
    have hstep : (T.nodeVal (h + 1) p : ℝ) ≤ shrinkFactor T.xmin * (T.nodeVal h (p / 2) : ℝ) := by
      have hp : p = 2 * (p / 2) ∨ p = 2 * (p / 2) + 1 := by omega
      rcases hp with hp | hp
      · conv_lhs => rw [hp]
        exact hratio.2.1
      · conv_lhs => rw [hp]
        exact hratio.2.2.2
    have hρ_nonneg : 0 ≤ shrinkFactor T.xmin := by
      have : (2 / 3 : ℝ) ≤ shrinkFactor T.xmin := le_max_right _ _
      linarith
    calc
      (T.nodeVal (h + 1) p : ℝ) ≤ shrinkFactor T.xmin * (T.nodeVal h (p / 2) : ℝ) := hstep
      _ ≤ shrinkFactor T.xmin * (shrinkFactor T.xmin ^ h * (T.root : ℝ)) :=
        mul_le_mul_of_nonneg_left hih hρ_nonneg
      _ = shrinkFactor T.xmin ^ (h + 1) * (T.root : ℝ) := by rw [pow_succ']; ring

/-- Termination: there exists a finite height `h` at which all nodes have value `≤ 1`
(`main.tex:156`). -/
theorem exists_all_le_one (T : BinarySumTree) : ∃ h : ℕ, ∀ p : ℕ, T.nodeVal h p ≤ 1 := by
  have hρ_pos : 0 < shrinkFactor T.xmin := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hρ_lt_one : shrinkFactor T.xmin < 1 :=
    max_lt (by linarith [T.hxmin_pos]) (by norm_num)
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hρ_pos) hρ_lt_one
  have hpos : (0 : ℝ) < 1 / ((T.root : ℝ) + 1) := by positivity
  obtain ⟨h, hh⟩ := (Metric.tendsto_atTop.mp hlim) (1 / ((T.root : ℝ) + 1)) hpos
  refine ⟨h, fun p ↦ ?_⟩
  by_contra hgt
  have h2 : 2 ≤ T.nodeVal h p := by omega
  have hle := T.nodeVal_le_shrink_pow_of_ge_two h p h2
  have hsmall := hh h (le_refl h)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (le_of_lt hρ_pos) h)] at hsmall
  have hmul : shrinkFactor T.xmin ^ h * (T.root : ℝ) < 1 := by
    have h1 : shrinkFactor T.xmin ^ h * ((T.root : ℝ) + 1) < 1 := by
      have := mul_lt_mul_of_pos_right hsmall (by positivity : (0 : ℝ) < (T.root : ℝ) + 1)
      rwa [one_div_mul_cancel (by positivity : ((T.root : ℝ) + 1) ≠ 0)] at this
    nlinarith [pow_nonneg (le_of_lt hρ_pos) h]
  have h2r : (2 : ℝ) ≤ (T.nodeVal h p : ℝ) := by exact_mod_cast h2
  linarith

/-- Minimum height `h_max` of the binary sum tree where every leaf has value `0` or `1`
(`main.tex:156`). -/
noncomputable def hMax (T : BinarySumTree) : ℕ := by
  classical
  exact Nat.find T.exists_all_le_one

/-- At height `h_max`, every node has value `≤ 1` (`main.tex:156`). -/
theorem nodeVal_hMax_le_one (T : BinarySumTree) (p : ℕ) : T.nodeVal T.hMax p ≤ 1 := by
  classical
  exact Nat.find_spec T.exists_all_le_one p

/-- Minimality of `h_max`: if every node at height `h` has value `≤ 1`, then `h_max ≤ h`. -/
theorem hMax_le_of_all_le_one (T : BinarySumTree) {h : ℕ} (hh : ∀ p : ℕ, T.nodeVal h p ≤ 1) :
    T.hMax ≤ h := by
  classical
  exact Nat.find_le hh

/-- Lower bound `h_max ≥ ln k / ln 2` (`main.tex:156`). -/
theorem hMax_ge_log_div_log_two (T : BinarySumTree) (hk : 1 ≤ T.root) :
    Real.log (T.root : ℝ) / Real.log 2 ≤ (T.hMax : ℝ) := by
  have hle_pow : T.root ≤ 2 ^ T.hMax := by
    calc
      T.root = ∑ p ∈ Finset.range (2 ^ T.hMax), T.nodeVal T.hMax p :=
        (T.sum_nodeVal_eq_root T.hMax).symm
      _ ≤ ∑ _p ∈ Finset.range (2 ^ T.hMax), 1 :=
        Finset.sum_le_sum fun p _ ↦ T.nodeVal_hMax_le_one p
      _ = 2 ^ T.hMax := by simp
  have hle_r : (T.root : ℝ) ≤ (2 : ℝ) ^ T.hMax := by exact_mod_cast hle_pow
  have hk_pos : (0 : ℝ) < (T.root : ℝ) := by exact_mod_cast (by omega : 0 < T.root)
  have hlog : Real.log (T.root : ℝ) ≤ (T.hMax : ℝ) * Real.log 2 := by
    calc
      Real.log (T.root : ℝ) ≤ Real.log ((2 : ℝ) ^ T.hMax) := Real.log_le_log hk_pos hle_r
      _ = (T.hMax : ℝ) * Real.log 2 := Real.log_pow 2 T.hMax
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact (div_le_iff₀ hlog2).mpr hlog

/-- Upper bound `h_max ≤ ⌈ln k / ln(1 / ρ)⌉₊ + 1 = O(ln k)` (`main.tex:156`). -/
theorem hMax_le_log_bound (T : BinarySumTree) (hk : 1 ≤ T.root) :
    T.hMax ≤ Nat.ceil (Real.log (T.root : ℝ) / Real.log (1 / shrinkFactor T.xmin)) + 1 := by
  classical
  set ρ : ℝ := shrinkFactor T.xmin
  set m : ℕ := Nat.ceil (Real.log (T.root : ℝ) / Real.log (1 / ρ)) + 1
  apply Nat.find_le
  intro p
  by_contra hgt
  have h2 : 2 ≤ T.nodeVal m p := by omega
  have hle := T.nodeVal_le_shrink_pow_of_ge_two m p h2
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hρ_lt : ρ < 1 := max_lt (by linarith [T.hxmin_pos]) (by norm_num)
  have hinv_gt : 1 < 1 / ρ := (one_lt_div hρ_pos).mpr hρ_lt
  have hlog_pos : 0 < Real.log (1 / ρ) := Real.log_pos hinv_gt
  have hm_gt : Real.log (T.root : ℝ) / Real.log (1 / ρ) < (m : ℝ) := by
    have h1 : Real.log (T.root : ℝ) / Real.log (1 / ρ) ≤
        (Nat.ceil (Real.log (T.root : ℝ) / Real.log (1 / ρ)) : ℝ) := Nat.le_ceil _
    have h2' : (m : ℝ) = (Nat.ceil (Real.log (T.root : ℝ) / Real.log (1 / ρ)) : ℝ) + 1 := by
      simp [m]
    linarith
  have hmul : Real.log (T.root : ℝ) < (m : ℝ) * Real.log (1 / ρ) :=
    (div_lt_iff₀ hlog_pos).mp hm_gt
  have hexp : (T.root : ℝ) < (1 / ρ) ^ m := by
    have hk_pos : (0 : ℝ) < (T.root : ℝ) := by exact_mod_cast (by omega : 0 < T.root)
    have hpow_pos : 0 < (1 / ρ) ^ m := by positivity
    rw [← Real.log_lt_log_iff hk_pos hpow_pos, Real.log_pow]
    exact hmul
  have hprod_lt : ρ ^ m * (T.root : ℝ) < 1 := by
    have h1 : ρ ^ m * (1 / ρ) ^ m = 1 := by
      rw [← mul_pow, mul_one_div_cancel (ne_of_gt hρ_pos), one_pow]
    have h2' : ρ ^ m * (T.root : ℝ) < ρ ^ m * (1 / ρ) ^ m :=
      mul_lt_mul_of_pos_left hexp (pow_pos hρ_pos m)
    linarith
  have h2r : (2 : ℝ) ≤ (T.nodeVal m p : ℝ) := by exact_mod_cast h2
  linarith

/-! ### Non-Trivial Node Counts (`main.tex:173`) -/

/-- The finite set of non-trivial nodes `(h, p)` across heights `0 ≤ h < h_max` with
`p < 2^h` and `2 ≤ k̂_h^p` (`main.tex:173`). -/
noncomputable def ntNodes (T : BinarySumTree) : Finset (ℕ × ℕ) :=
  (Finset.range T.hMax).biUnion fun h ↦
    ((Finset.range (2 ^ h)).filter fun p ↦ 2 ≤ T.nodeVal h p).image fun p ↦ (h, p)

/-- The number `N_h` of non-trivial nodes at height `h` (`main.tex:173`). -/
noncomputable def nontrivialCount (T : BinarySumTree) (h : ℕ) : ℕ :=
  ((Finset.range (2 ^ h)).filter fun p ↦ 2 ≤ T.nodeVal h p).card

/-- At every height `h`, `2 * N_h ≤ k` (`main.tex:173`). -/
theorem nontrivialCount_level_le (T : BinarySumTree) (h : ℕ) :
    2 * T.nontrivialCount h ≤ T.root := by
  have hsum :
      2 * T.nontrivialCount h ≤
        ∑ p ∈ (Finset.range (2 ^ h)).filter (fun p ↦ 2 ≤ T.nodeVal h p), T.nodeVal h p := by
    calc
      2 * T.nontrivialCount h
        = ∑ _p ∈ (Finset.range (2 ^ h)).filter (fun p ↦ 2 ≤ T.nodeVal h p), 2 := by
          simp [nontrivialCount, mul_comm]
      _ ≤ ∑ p ∈ (Finset.range (2 ^ h)).filter (fun p ↦ 2 ≤ T.nodeVal h p), T.nodeVal h p :=
        Finset.sum_le_sum fun p hp ↦ (Finset.mem_filter.mp hp).2
  have hsub :
      ∑ p ∈ (Finset.range (2 ^ h)).filter (fun p ↦ 2 ≤ T.nodeVal h p), T.nodeVal h p ≤
        ∑ p ∈ Finset.range (2 ^ h), T.nodeVal h p :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  rw [T.sum_nodeVal_eq_root h] at hsub
  omega

/-- Exact count of positive nodes at height `h + 1` increases by `N_h`:
`posCount(h + 1) = posCount(h) + N_h`. -/
private theorem posCount_succ (T : BinarySumTree) (h : ℕ) :
    ((Finset.range (2 ^ (h + 1))).filter fun q ↦ 1 ≤ T.nodeVal (h + 1) q).card =
      ((Finset.range (2 ^ h)).filter fun p ↦ 1 ≤ T.nodeVal h p).card +
        T.nontrivialCount h := by
  have hcard_eq (m : ℕ) (P : ℕ → Prop) [DecidablePred P] :
      ((Finset.range m).filter P).card = ∑ i ∈ Finset.range m, if P i then 1 else 0 := by
    simp [Finset.sum_boole]
  rw [hcard_eq, hcard_eq, nontrivialCount, hcard_eq, pow_succ', sum_range_two_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h0 : T.nodeVal h p = 0
  · obtain ⟨hl, hr⟩ := T.nodeVal_children_of_eq_zero h0
    simp [h0, hl, hr]
  · by_cases h1 : T.nodeVal h p = 1
    · obtain ⟨hl, hr⟩ := T.nodeVal_children_of_eq_one h1
      simp [h1, hl, hr]
    · have h2 : 2 ≤ T.nodeVal h p := by omega
      obtain ⟨hl, hr, _, _⟩ := T.nodeVal_children_pos_of_ge_two h2
      have h1' : 1 ≤ T.nodeVal h p := by omega
      simp [h2, h1', hl, hr]

/-- Helper: level-indexed node sets `(h, p)` are pairwise disjoint across distinct heights `h`. -/
private theorem pairwiseDisjoint_levelNodes (n : ℕ) (S : ℕ → Finset ℕ) :
    Set.PairwiseDisjoint (↑(Finset.range n) : Set ℕ)
      (fun h ↦ (S h).image fun p ↦ (h, p)) := by
  intro h₁ _ h₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro x hx₁ hx₂
  rcases Finset.mem_image.mp hx₁ with ⟨_, _, rfl⟩
  rcases Finset.mem_image.mp hx₂ with ⟨_, _, heq⟩
  exact hne (Prod.mk.inj heq).1.symm

/-- Level-by-level sum over `ntNodes T`. -/
theorem sum_ntNodes {M : Type*} [AddCommMonoid M] (T : BinarySumTree) (f : ℕ × ℕ → M) :
    ∑ v ∈ T.ntNodes, f v =
      ∑ h ∈ Finset.range T.hMax,
        ∑ p ∈ (Finset.range (2 ^ h)).filter (fun p ↦ 2 ≤ T.nodeVal h p), f (h, p) := by
  rw [ntNodes, Finset.sum_biUnion (pairwiseDisjoint_levelNodes T.hMax _)]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Finset.sum_image (fun _ _ _ _ h' ↦ (Prod.mk.inj h').2)]

/-- Membership characterization for `ntNodes T`. -/
theorem mem_ntNodes_iff (T : BinarySumTree) (v : ℕ × ℕ) :
    v ∈ T.ntNodes ↔ v.1 < T.hMax ∧ v.2 < 2 ^ v.1 ∧ 2 ≤ T.nodeVal v.1 v.2 := by
  simp only [ntNodes, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨h, hh, p, ⟨hp, hge⟩, rfl⟩
    exact ⟨hh, hp, hge⟩
  · rintro ⟨hh, hp, hge⟩
    exact ⟨v.1, hh, v.2, ⟨hp, hge⟩, rfl⟩

/-- Exact total count of non-trivial nodes in a binary sum tree with `k ≥ 1`:
`|ntNodes T| = k - 1`. -/
theorem card_ntNodes_eq (T : BinarySumTree) (hk : 1 ≤ T.root) :
    T.ntNodes.card = T.root - 1 := by
  have hcard_nt : T.ntNodes.card = ∑ h ∈ Finset.range T.hMax, T.nontrivialCount h := by
    rw [ntNodes, Finset.card_biUnion (pairwiseDisjoint_levelNodes T.hMax _)]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h' ↦ (Prod.mk.inj h').2)]
    rfl
  have htel :
      ∀ d : ℕ,
        ((Finset.range (2 ^ d)).filter fun q ↦ 1 ≤ T.nodeVal d q).card =
          1 + ∑ h ∈ Finset.range d, T.nontrivialCount h := by
    intro d
    induction d with
    | zero =>
      rw [pow_zero, Finset.range_one, Finset.filter_singleton]
      simp [hk]
    | succ d ih =>
      rw [posCount_succ, ih, Finset.sum_range_succ]
      omega
  have hleaves :
      ((Finset.range (2 ^ T.hMax)).filter fun q ↦ 1 ≤ T.nodeVal T.hMax q).card = T.root := by
    have hsum := T.sum_nodeVal_eq_root T.hMax
    rw [← hsum, Finset.card_filter]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hle := T.nodeVal_hMax_le_one q
    by_cases h1 : 1 ≤ T.nodeVal T.hMax q <;> simp [h1] <;> omega
  have htot := htel T.hMax
  rw [hleaves] at htot
  omega

/-! ### Telescoping Phase Recursion (Sharp Repaired Eq. `doublesum`, `main.tex:164-171`) -/

/-- Exact telescoping phase relation across a binary sum tree (sharp sign-repaired Eq. `doublesum`,
`main.tex:164-171`): for any phase map `θ : ℕ → ℝ` with `θ 0 = 0` and probe angles `φ : ℕ → ℕ → ℝ`,
setting `ω h p = θ(k̂_{h+1}^{2p}) + θ(k̂_{h+1}^{2p+1}) - θ(k̂_h^p) + φ h p` at every non-trivial
node yields `θ(k) = k · θ(1) - ∑_{(h, p) ∈ ntNodes T} (ω h p - φ h p)`. -/
theorem theta_root_eq_telescoping (T : BinarySumTree) (θ : ℕ → ℝ) (hθ0 : θ 0 = 0)
    (φ : ℕ → ℕ → ℝ) :
    θ T.root =
      (T.root : ℝ) * θ 1 -
        ∑ v ∈ T.ntNodes,
          (sandwichOmega (θ (T.nodeVal (v.1 + 1) (2 * v.2)))
            (θ (T.nodeVal (v.1 + 1) (2 * v.2 + 1)))
            (θ (T.nodeVal v.1 v.2)) (φ v.1 v.2) - φ v.1 v.2) := by
  have hstep (h : ℕ) :
      (∑ p ∈ Finset.range (2 ^ h), θ (T.nodeVal h p)) =
        (∑ q ∈ Finset.range (2 ^ (h + 1)), θ (T.nodeVal (h + 1) q)) -
          ∑ p ∈ (Finset.range (2 ^ h)).filter (fun p ↦ 2 ≤ T.nodeVal h p),
            (sandwichOmega (θ (T.nodeVal (h + 1) (2 * p)))
              (θ (T.nodeVal (h + 1) (2 * p + 1)))
              (θ (T.nodeVal h p)) (φ h p) - φ h p) := by
    rw [pow_succ', sum_range_two_mul]
    have hsplit :
        ∑ p ∈ Finset.range (2 ^ h),
            (θ (T.nodeVal (h + 1) (2 * p)) + θ (T.nodeVal (h + 1) (2 * p + 1)) -
              θ (T.nodeVal h p)) =
          ∑ p ∈ (Finset.range (2 ^ h)).filter (fun p ↦ 2 ≤ T.nodeVal h p),
            (sandwichOmega (θ (T.nodeVal (h + 1) (2 * p)))
              (θ (T.nodeVal (h + 1) (2 * p + 1)))
              (θ (T.nodeVal h p)) (φ h p) - φ h p) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 ^ h))
        (fun p ↦ 2 ≤ T.nodeVal h p)]
      have htriv :
          ∑ p ∈ (Finset.range (2 ^ h)).filter (fun p ↦ ¬2 ≤ T.nodeVal h p),
              (θ (T.nodeVal (h + 1) (2 * p)) + θ (T.nodeVal (h + 1) (2 * p + 1)) -
                θ (T.nodeVal h p)) = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hle : T.nodeVal h p ≤ 1 := by
          have := (Finset.mem_filter.mp hp).2; omega
        by_cases h0 : T.nodeVal h p = 0
        · obtain ⟨hl, hr⟩ := T.nodeVal_children_of_eq_zero h0
          simp [h0, hl, hr, hθ0]
        · have h1 : T.nodeVal h p = 1 := by omega
          obtain ⟨hl, hr⟩ := T.nodeVal_children_of_eq_one h1
          simp [h1, hl, hr, hθ0]
      rw [htriv, add_zero]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [sandwichOmega_sub_phi]
    rw [← hsplit, Finset.sum_sub_distrib]
    ring
  have htel (d : ℕ) :
      θ T.root =
        (∑ q ∈ Finset.range (2 ^ d), θ (T.nodeVal d q)) -
          ∑ h ∈ Finset.range d,
            ∑ p ∈ (Finset.range (2 ^ h)).filter (fun p ↦ 2 ≤ T.nodeVal h p),
              (sandwichOmega (θ (T.nodeVal (h + 1) (2 * p)))
                (θ (T.nodeVal (h + 1) (2 * p + 1)))
                (θ (T.nodeVal h p)) (φ h p) - φ h p) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [ih, hstep d, Finset.sum_range_succ]
      ring
  have hleaf : ∑ q ∈ Finset.range (2 ^ T.hMax), θ (T.nodeVal T.hMax q) = (T.root : ℝ) * θ 1 := by
    have hsum_cast : (T.root : ℝ) = ∑ q ∈ Finset.range (2 ^ T.hMax), (T.nodeVal T.hMax q : ℝ) := by
      exact_mod_cast (T.sum_nodeVal_eq_root T.hMax).symm
    rw [hsum_cast, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hle := T.nodeVal_hMax_le_one q
    by_cases h0 : T.nodeVal T.hMax q = 0
    · simp [h0, hθ0]
    · have h1 : T.nodeVal T.hMax q = 1 := by omega
      simp [h1]
  rw [htel T.hMax, hleaf, T.sum_ntNodes]

/-! ### Concavity Constant and Optimal `q = 1 / 2` Square-Root Tree Sum -/

/-- Concavity gap `δ(x_min) = √c₀ + √(1 - c₀) - 1 > 0` where `c₀ = min(x_min, 1 / 3)`. -/
noncomputable def sqrtSplitGap (xmin : ℝ) : ℝ :=
  Real.sqrt (minChildFrac xmin) + Real.sqrt (1 - minChildFrac xmin) - 1

/-- Tree constant `C_tree(x_min) = (√c₀ + √(1 - c₀) - 1)⁻¹ > 0`. -/
noncomputable def treeConst (xmin : ℝ) : ℝ :=
  (sqrtSplitGap xmin)⁻¹

/-- Positivity of `sqrtSplitGap xmin` for every `0 < xmin`. -/
theorem sqrtSplitGap_pos {xmin : ℝ} (hxmin : 0 < xmin) : 0 < sqrtSplitGap xmin := by
  set c : ℝ := minChildFrac xmin
  have hc_pos : 0 < c := lt_min hxmin (by norm_num)
  have hc_le : c ≤ 1 / 3 := min_le_right _ _
  have h1c_pos : 0 < 1 - c := by linarith
  have hprod_pos : 0 < Real.sqrt c * Real.sqrt (1 - c) :=
    mul_pos (Real.sqrt_pos.mpr hc_pos) (Real.sqrt_pos.mpr h1c_pos)
  have hsq : (Real.sqrt c + Real.sqrt (1 - c)) ^ 2 =
      1 + 2 * (Real.sqrt c * Real.sqrt (1 - c)) := by
    have h1 := Real.sq_sqrt (le_of_lt hc_pos)
    have h2 := Real.sq_sqrt (le_of_lt h1c_pos)
    nlinarith
  have hsum_gt : 1 < Real.sqrt c + Real.sqrt (1 - c) := by
    nlinarith [Real.sqrt_nonneg c, Real.sqrt_nonneg (1 - c)]
  simp only [sqrtSplitGap]
  linarith

/-- Positivity of `treeConst xmin` for every `0 < xmin`. -/
theorem treeConst_pos {xmin : ℝ} (hxmin : 0 < xmin) : 0 < treeConst xmin :=
  inv_pos.mpr (sqrtSplitGap_pos hxmin)

/-- Concavity lower bound: for any `a, b ≥ 0` with `a + b = n` and `a, b ≥ c n` (`0 < c ≤ 1/2`),
`√a + √b ≥ (√c + √(1 - c)) √n`. -/
theorem sqrt_add_sqrt_ge_of_balanced {a b n c : ℝ}
    (hc_pos : 0 < c) (hc_le : c ≤ 1 / 2) (hn_nonneg : 0 ≤ n)
    (hsum : a + b = n) (ha : c * n ≤ a) (hb : c * n ≤ b) :
    (Real.sqrt c + Real.sqrt (1 - c)) * Real.sqrt n ≤ Real.sqrt a + Real.sqrt b := by
  have ha_nonneg : 0 ≤ a := le_trans (by positivity) ha
  have hb_nonneg : 0 ≤ b := le_trans (by positivity) hb
  have h1c_nonneg : 0 ≤ 1 - c := by linarith
  have hprod : c * (1 - c) * n ^ 2 ≤ a * b := by
    have hfactor : a * b - c * (1 - c) * n ^ 2 = (a - c * n) * (b - c * n) := by
      nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  have hsqrt_prod : Real.sqrt (c * (1 - c)) * n ≤ Real.sqrt (a * b) := by
    calc
      Real.sqrt (c * (1 - c)) * n = Real.sqrt (c * (1 - c) * n ^ 2) := by
        rw [Real.sqrt_mul (by positivity : 0 ≤ c * (1 - c)), Real.sqrt_sq hn_nonneg]
      _ ≤ Real.sqrt (a * b) := Real.sqrt_le_sqrt hprod
  have hsq_lhs : ((Real.sqrt c + Real.sqrt (1 - c)) * Real.sqrt n) ^ 2 =
      n + 2 * (Real.sqrt (c * (1 - c)) * n) := by
    have hmul := Real.sqrt_mul (le_of_lt hc_pos) (1 - c)
    have h1 := Real.sq_sqrt (le_of_lt hc_pos)
    have h2 := Real.sq_sqrt h1c_nonneg
    rw [mul_pow, Real.sq_sqrt hn_nonneg]
    nlinarith
  have hsq_rhs : (Real.sqrt a + Real.sqrt b) ^ 2 = n + 2 * Real.sqrt (a * b) := by
    have hmul := Real.sqrt_mul ha_nonneg b
    have h1 := Real.sq_sqrt ha_nonneg
    have h2 := Real.sq_sqrt hb_nonneg
    nlinarith
  have hsq_le : ((Real.sqrt c + Real.sqrt (1 - c)) * Real.sqrt n) ^ 2 ≤
      (Real.sqrt a + Real.sqrt b) ^ 2 := by linarith
  nlinarith [Real.sqrt_nonneg c, Real.sqrt_nonneg (1 - c), Real.sqrt_nonneg n,
    Real.sqrt_nonneg a, Real.sqrt_nonneg b]

/-- Subtree sum of `√k̂` over all nodes with value strictly greater than threshold `thresh`
(for `thresh = 1`, this is all non-trivial nodes `2 ≤ k̂`; for `thresh = k'`, this is the
truncated tree of Section III, `main.tex:198`). -/
private noncomputable def subtreeSqrtSum (T : BinarySumTree) (thresh : ℕ) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | d + 1, h, p =>
    if thresh < T.nodeVal h p then
      Real.sqrt (T.nodeVal h p : ℝ) +
        T.subtreeSqrtSum thresh d (h + 1) (2 * p) +
        T.subtreeSqrtSum thresh d (h + 1) (2 * p + 1)
    else 0

private theorem subtreeSqrtSum_eq_level_sum (T : BinarySumTree) (thresh d h p : ℕ) :
    T.subtreeSqrtSum thresh d h p =
      ∑ j ∈ Finset.range d,
        ∑ r ∈ Finset.range (2 ^ j),
          if thresh < T.nodeVal (h + j) (p * 2 ^ j + r) then
            Real.sqrt (T.nodeVal (h + j) (p * 2 ^ j + r) : ℝ)
          else 0 := by
  induction d generalizing h p with
  | zero => simp [subtreeSqrtSum]
  | succ d ih =>
    simp only [subtreeSqrtSum]
    by_cases hgt : thresh < T.nodeVal h p
    · simp only [hgt, ↓reduceIte]
      rw [ih (h + 1) (2 * p), ih (h + 1) (2 * p + 1), Finset.sum_range_succ']
      simp only [Nat.add_zero, pow_zero, mul_one, Finset.range_one, Finset.sum_singleton,
        Nat.add_zero, hgt, ↓reduceIte]
      rw [add_assoc, add_comm (Real.sqrt (T.nodeVal h p : ℝ)), add_left_inj]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hrange : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; ring
      rw [hrange, Finset.sum_range_add]
      congr 1
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        have h1 : h + (j + 1) = h + 1 + j := by omega
        have h2 : p * (2 ^ j + 2 ^ j) + r = 2 * p * 2 ^ j + r := by ring
        rw [h1, h2]
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        have h1 : h + (j + 1) = h + 1 + j := by omega
        have h2 : p * (2 ^ j + 2 ^ j) + (2 ^ j + r) = (2 * p + 1) * 2 ^ j + r := by ring
        rw [h1, h2]
    · simp only [hgt, ↓reduceIte]
      have hdesc : ∀ j r, r < 2 ^ j → T.nodeVal (h + j) (p * 2 ^ j + r) ≤ thresh := by
        intro j
        induction j with
        | zero =>
          intro r hr
          have hr0 : r = 0 := by omega
          subst hr0
          simp only [Nat.add_zero, pow_zero, mul_one]
          omega
        | succ j ihj =>
          intro r hr
          have hdiv : r / 2 < 2 ^ j := by
            have : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ']
            omega
          have hpar := ihj (r / 2) hdiv
          have hq : p * 2 ^ (j + 1) + r = 2 * (p * 2 ^ j + r / 2) ∨
              p * 2 ^ (j + 1) + r = 2 * (p * 2 ^ j + r / 2) + 1 := by
            have hmul : p * 2 ^ (j + 1) = 2 * (p * 2 ^ j) := by rw [pow_succ']; ring
            omega
          have hsum := T.nodeVal_children_sum (h + j) (p * 2 ^ j + r / 2)
          have hidx : h + (j + 1) = (h + j) + 1 := by omega
          rw [hidx]
          rcases hq with hq | hq <;> (rw [hq]; omega)
      symm
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun r hr ↦ ?_
      have hle := hdesc j r (Finset.mem_range.mp hr)
      have hnot : ¬thresh < T.nodeVal (h + j) (p * 2 ^ j + r) := by omega
      simp [hnot]

/-- Key inductive square-root bound for `thresh = 1`: for every `d h p`,
`subtreeSqrtSum 1 d h p ≤ C_tree(x_min) * (k̂_h^p - √k̂_h^p)`. -/
private theorem subtreeSqrtSum_one_le (T : BinarySumTree) (d h p : ℕ) :
    T.subtreeSqrtSum 1 d h p ≤
      treeConst T.xmin * ((T.nodeVal h p : ℝ) - Real.sqrt (T.nodeVal h p : ℝ)) := by
  have hC_pos : 0 < treeConst T.xmin := treeConst_pos T.hxmin_pos
  have hgap_pos : 0 < sqrtSplitGap T.xmin := sqrtSplitGap_pos T.hxmin_pos
  have hc_pos : 0 < minChildFrac T.xmin := lt_min T.hxmin_pos (by norm_num)
  have hc_le : minChildFrac T.xmin ≤ 1 / 2 := le_trans (min_le_right _ _) (by norm_num)
  induction d generalizing h p with
  | zero =>
    simp only [subtreeSqrtSum]
    have hge : Real.sqrt (T.nodeVal h p : ℝ) ≤ (T.nodeVal h p : ℝ) := by
      cases hn : T.nodeVal h p with
      | zero => simp
      | succ m =>
        have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        have hsq : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
        calc
          Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ Real.sqrt (((m + 1 : ℕ) : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = ((m + 1 : ℕ) : ℝ) := Real.sqrt_sq (by positivity)
    exact mul_nonneg (le_of_lt hC_pos) (sub_nonneg.mpr hge)
  | succ d ih =>
    simp only [subtreeSqrtSum]
    by_cases h2 : 1 < T.nodeVal h p
    · simp only [h2, ↓reduceIte]
      have hge2 : 2 ≤ T.nodeVal h p := h2
      have hihL := ih (h + 1) (2 * p)
      have hihR := ih (h + 1) (2 * p + 1)
      have hsum : (T.nodeVal (h + 1) (2 * p) : ℝ) + (T.nodeVal (h + 1) (2 * p + 1) : ℝ) =
          (T.nodeVal h p : ℝ) := by
        exact_mod_cast T.nodeVal_children_sum h p
      have hratio := T.nodeVal_children_ratio_bounds hge2
      have hsqrt_sum := sqrt_add_sqrt_ge_of_balanced hc_pos hc_le (Nat.cast_nonneg _)
        hsum hratio.1 hratio.2.2.1
      have hCgap : treeConst T.xmin * sqrtSplitGap T.xmin = 1 :=
        inv_mul_cancel₀ (ne_of_gt hgap_pos)
      have hsq_nonneg : 0 ≤ Real.sqrt (T.nodeVal h p : ℝ) := Real.sqrt_nonneg _
      have h1 :
          treeConst T.xmin * (Real.sqrt (T.nodeVal (h + 1) (2 * p) : ℝ) +
              Real.sqrt (T.nodeVal (h + 1) (2 * p + 1) : ℝ)) ≥
            treeConst T.xmin * Real.sqrt (T.nodeVal h p : ℝ) +
              Real.sqrt (T.nodeVal h p : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hsqrt_sum (le_of_lt hC_pos)
        have hexp : treeConst T.xmin * ((Real.sqrt (minChildFrac T.xmin) +
              Real.sqrt (1 - minChildFrac T.xmin)) * Real.sqrt (T.nodeVal h p : ℝ)) =
            treeConst T.xmin * Real.sqrt (T.nodeVal h p : ℝ) +
              (treeConst T.xmin * sqrtSplitGap T.xmin) * Real.sqrt (T.nodeVal h p : ℝ) := by
          simp only [sqrtSplitGap]; ring
        rw [hexp, hCgap, one_mul] at hmul
        exact hmul
      have hsum_mul :
          treeConst T.xmin * ((T.nodeVal (h + 1) (2 * p) : ℝ) +
              (T.nodeVal (h + 1) (2 * p + 1) : ℝ)) =
            treeConst T.xmin * (T.nodeVal h p : ℝ) := by
        rw [hsum]
      linarith
    · simp only [h2, ↓reduceIte]
      have hge : Real.sqrt (T.nodeVal h p : ℝ) ≤ (T.nodeVal h p : ℝ) := by
        cases hn : T.nodeVal h p with
        | zero => simp
        | succ m =>
          have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
          have hsq : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
          calc
            Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ Real.sqrt (((m + 1 : ℕ) : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
            _ = ((m + 1 : ℕ) : ℝ) := Real.sqrt_sq (by positivity)
      exact mul_nonneg (le_of_lt hC_pos) (sub_nonneg.mpr hge)

/-- Main Cauchy-Schwarz-optimal square-root sum bound across all non-trivial nodes of `T`:
`∑_{v ∈ ntNodes T} √k̂_v ≤ C_tree(x_min) * (k - √k) ≤ C_tree(x_min) * k`
(sharp repair of `main.tex:175-186`). -/
theorem sum_sqrt_ntNodes_le (T : BinarySumTree) :
    ∑ v ∈ T.ntNodes, Real.sqrt (T.nodeVal v.1 v.2 : ℝ) ≤
      treeConst T.xmin * ((T.root : ℝ) - Real.sqrt (T.root : ℝ)) := by
  have hbi :
      ∑ v ∈ T.ntNodes, Real.sqrt (T.nodeVal v.1 v.2 : ℝ) =
        T.subtreeSqrtSum 1 T.hMax 0 0 := by
    rw [T.sum_ntNodes, subtreeSqrtSum_eq_level_sum T 1 T.hMax 0 0]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    simp only [Nat.zero_add, zero_mul, ← Finset.sum_filter]
    rfl
  rw [hbi]
  simpa only [nodeVal_zero_zero] using T.subtreeSqrtSum_one_le T.hMax 0 0

/-- Corollary: `∑_{v ∈ ntNodes T} √k̂_v ≤ C_tree(x_min) * k`. -/
theorem sum_sqrt_ntNodes_le_mul_root (T : BinarySumTree) :
    ∑ v ∈ T.ntNodes, Real.sqrt (T.nodeVal v.1 v.2 : ℝ) ≤ treeConst T.xmin * (T.root : ℝ) := by
  have h1 := T.sum_sqrt_ntNodes_le
  have hC := le_of_lt (treeConst_pos T.hxmin_pos)
  have hsq : 0 ≤ Real.sqrt (T.root : ℝ) := Real.sqrt_nonneg _
  nlinarith

/-! ### Truncated Sum Trees with Leaf Threshold `k' ≥ 1` (`main.tex:198`) -/

/-- The finite set of internal nodes strictly above threshold `k'` in a truncated binary sum tree
(`main.tex:198`). -/
noncomputable def ntNodesAbove (T : BinarySumTree) (k' : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range T.hMax).biUnion fun h ↦
    ((Finset.range (2 ^ h)).filter fun p ↦ k' < T.nodeVal h p).image fun p ↦ (h, p)

/-- Membership characterization for `ntNodesAbove T k'`. -/
theorem mem_ntNodesAbove_iff (T : BinarySumTree) (k' : ℕ) (v : ℕ × ℕ) :
    v ∈ T.ntNodesAbove k' ↔ v.1 < T.hMax ∧ v.2 < 2 ^ v.1 ∧ k' < T.nodeVal v.1 v.2 := by
  simp only [ntNodesAbove, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_filter]
  constructor
  · rintro ⟨h, hh, p, ⟨hp, hgt⟩, rfl⟩
    exact ⟨hh, hp, hgt⟩
  · rintro ⟨hh, hp, hgt⟩
    exact ⟨v.1, hh, v.2, ⟨hp, hgt⟩, rfl⟩

private theorem subtreeSqrtSum_trunc_le (T : BinarySumTree) {k' : ℕ} (hk' : 1 ≤ k') (d h p : ℕ)
    (hlo : minChildFrac T.xmin * (k' : ℝ) ≤ (T.nodeVal h p : ℝ)) :
    T.subtreeSqrtSum k' d h p ≤
      (treeConst T.xmin / Real.sqrt (minChildFrac T.xmin * (k' : ℝ))) * (T.nodeVal h p : ℝ) -
        treeConst T.xmin * Real.sqrt (T.nodeVal h p : ℝ) := by
  have hC_pos : 0 < treeConst T.xmin := treeConst_pos T.hxmin_pos
  have hgap_pos : 0 < sqrtSplitGap T.xmin := sqrtSplitGap_pos T.hxmin_pos
  have hc_pos : 0 < minChildFrac T.xmin := lt_min T.hxmin_pos (by norm_num)
  have hc_le : minChildFrac T.xmin ≤ 1 / 2 := le_trans (min_le_right _ _) (by norm_num)
  have hk'_pos : (0 : ℝ) < (k' : ℝ) := by exact_mod_cast (by omega : 0 < k')
  have hck'_pos : 0 < minChildFrac T.xmin * (k' : ℝ) := mul_pos hc_pos hk'_pos
  have hbase (n : ℝ) (hn : minChildFrac T.xmin * (k' : ℝ) ≤ n) :
      0 ≤ (treeConst T.xmin / Real.sqrt (minChildFrac T.xmin * (k' : ℝ))) * n -
        treeConst T.xmin * Real.sqrt n := by
    have hsq_le : Real.sqrt (minChildFrac T.xmin * (k' : ℝ)) ≤ Real.sqrt n := Real.sqrt_le_sqrt hn
    have hsq_pos : 0 < Real.sqrt (minChildFrac T.xmin * (k' : ℝ)) := Real.sqrt_pos.mpr hck'_pos
    have h1 : Real.sqrt n ≤ n / Real.sqrt (minChildFrac T.xmin * (k' : ℝ)) := by
      rw [le_div_iff₀ hsq_pos]
      calc
        Real.sqrt n * Real.sqrt (minChildFrac T.xmin * (k' : ℝ))
          ≤ Real.sqrt n * Real.sqrt n := mul_le_mul_of_nonneg_left hsq_le (Real.sqrt_nonneg n)
        _ = n := Real.mul_self_sqrt (le_trans (le_of_lt hck'_pos) hn)
    have h2 : treeConst T.xmin * Real.sqrt n ≤
        treeConst T.xmin * (n / Real.sqrt (minChildFrac T.xmin * (k' : ℝ))) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt hC_pos)
    have h3 : treeConst T.xmin * (n / Real.sqrt (minChildFrac T.xmin * (k' : ℝ))) =
        (treeConst T.xmin / Real.sqrt (minChildFrac T.xmin * (k' : ℝ))) * n := by ring
    linarith
  induction d generalizing h p with
  | zero =>
    simp only [subtreeSqrtSum]
    exact hbase (T.nodeVal h p : ℝ) hlo
  | succ d ih =>
    simp only [subtreeSqrtSum]
    by_cases hgt : k' < T.nodeVal h p
    · simp only [hgt, ↓reduceIte]
      have hge2 : 2 ≤ T.nodeVal h p := by omega
      have hratio := T.nodeVal_children_ratio_bounds hge2
      have hn_gt : (k' : ℝ) < (T.nodeVal h p : ℝ) := by exact_mod_cast hgt
      have hloL : minChildFrac T.xmin * (k' : ℝ) ≤ (T.nodeVal (h + 1) (2 * p) : ℝ) := by
        nlinarith [hratio.1]
      have hloR : minChildFrac T.xmin * (k' : ℝ) ≤ (T.nodeVal (h + 1) (2 * p + 1) : ℝ) := by
        nlinarith [hratio.2.2.1]
      have hihL := ih (h + 1) (2 * p) hloL
      have hihR := ih (h + 1) (2 * p + 1) hloR
      have hsum : (T.nodeVal (h + 1) (2 * p) : ℝ) + (T.nodeVal (h + 1) (2 * p + 1) : ℝ) =
          (T.nodeVal h p : ℝ) := by
        exact_mod_cast T.nodeVal_children_sum h p
      have hsqrt_sum := sqrt_add_sqrt_ge_of_balanced hc_pos hc_le (Nat.cast_nonneg _)
        hsum hratio.1 hratio.2.2.1
      have hCgap : treeConst T.xmin * sqrtSplitGap T.xmin = 1 :=
        inv_mul_cancel₀ (ne_of_gt hgap_pos)
      have h1 :
          treeConst T.xmin * (Real.sqrt (T.nodeVal (h + 1) (2 * p) : ℝ) +
              Real.sqrt (T.nodeVal (h + 1) (2 * p + 1) : ℝ)) ≥
            treeConst T.xmin * Real.sqrt (T.nodeVal h p : ℝ) +
              Real.sqrt (T.nodeVal h p : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hsqrt_sum (le_of_lt hC_pos)
        have hexp : treeConst T.xmin * ((Real.sqrt (minChildFrac T.xmin) +
              Real.sqrt (1 - minChildFrac T.xmin)) * Real.sqrt (T.nodeVal h p : ℝ)) =
            treeConst T.xmin * Real.sqrt (T.nodeVal h p : ℝ) +
              (treeConst T.xmin * sqrtSplitGap T.xmin) * Real.sqrt (T.nodeVal h p : ℝ) := by
          simp only [sqrtSplitGap]; ring
        rw [hexp, hCgap, one_mul] at hmul
        exact hmul
      have hsum_mul :
          (treeConst T.xmin / Real.sqrt (minChildFrac T.xmin * (k' : ℝ))) *
              ((T.nodeVal (h + 1) (2 * p) : ℝ) + (T.nodeVal (h + 1) (2 * p + 1) : ℝ)) =
            (treeConst T.xmin / Real.sqrt (minChildFrac T.xmin * (k' : ℝ))) *
              (T.nodeVal h p : ℝ) := by
        rw [hsum]
      linarith
    · simp only [hgt, ↓reduceIte]
      exact hbase (T.nodeVal h p : ℝ) hlo

/-- Sharp truncated-tree bounds for leaf threshold `k' ≥ 1` (`main.tex:198`):
with optimal `q = 1 / 2` allocation, the square-root sum scales as `O(k / √k')`, so total
`U`-applications scale as `O((k² / k') ε⁻² s_min⁻⁶)` (a `Θ(k')` reduction), while the total
number of projective measurements scales as `O((k² / k'²) ε⁻² s_min⁻⁶)` (a `Θ(k'²)` reduction). -/
theorem truncated_runtime_and_measurements_le (T : BinarySumTree) {k' : ℕ}
    (hk' : 1 ≤ k') (hk : k' ≤ T.root) :
    (∑ v ∈ T.ntNodesAbove k', Real.sqrt (T.nodeVal v.1 v.2 : ℝ)) ≤
        (treeConst T.xmin / Real.sqrt (minChildFrac T.xmin)) * ((T.root : ℝ) / Real.sqrt (k' : ℝ)) ∧
      (∑ v ∈ T.ntNodesAbove k', (Real.sqrt (T.nodeVal v.1 v.2 : ℝ))⁻¹) ≤
        (treeConst T.xmin / Real.sqrt (minChildFrac T.xmin)) *
          ((T.root : ℝ) / ((k' : ℝ) * Real.sqrt (k' : ℝ))) := by
  have hbi :
      ∑ v ∈ T.ntNodesAbove k', Real.sqrt (T.nodeVal v.1 v.2 : ℝ) =
        T.subtreeSqrtSum k' T.hMax 0 0 := by
    rw [ntNodesAbove, Finset.sum_biUnion (pairwiseDisjoint_levelNodes T.hMax _),
      subtreeSqrtSum_eq_level_sum T k' T.hMax 0 0]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Finset.sum_image (fun _ _ _ _ h' ↦ (Prod.mk.inj h').2)]
    simp only [Nat.zero_add, zero_mul, ← Finset.sum_filter]
  have hc_pos : 0 < minChildFrac T.xmin := lt_min T.hxmin_pos (by norm_num)
  have hc_le1 : minChildFrac T.xmin ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
  have hk'_pos : (0 : ℝ) < (k' : ℝ) := by exact_mod_cast (by omega : 0 < k')
  have hlo : minChildFrac T.xmin * (k' : ℝ) ≤ (T.nodeVal 0 0 : ℝ) := by
    simp only [nodeVal_zero_zero]
    have hkr : (k' : ℝ) ≤ (T.root : ℝ) := by exact_mod_cast hk
    nlinarith
  have hbound1 :
      ∑ v ∈ T.ntNodesAbove k', Real.sqrt (T.nodeVal v.1 v.2 : ℝ) ≤
        (treeConst T.xmin / Real.sqrt (minChildFrac T.xmin)) *
          ((T.root : ℝ) / Real.sqrt (k' : ℝ)) := by
    rw [hbi]
    have h1 := T.subtreeSqrtSum_trunc_le hk' T.hMax 0 0 hlo
    simp only [nodeVal_zero_zero] at h1
    have hC := le_of_lt (treeConst_pos T.hxmin_pos)
    have hsq_nonneg : 0 ≤ Real.sqrt (T.root : ℝ) := Real.sqrt_nonneg _
    have hsplit :
        (treeConst T.xmin / Real.sqrt (minChildFrac T.xmin * (k' : ℝ))) * (T.root : ℝ) =
          (treeConst T.xmin / Real.sqrt (minChildFrac T.xmin)) *
            ((T.root : ℝ) / Real.sqrt (k' : ℝ)) := by
      rw [Real.sqrt_mul (le_of_lt hc_pos)]
      ring
    linarith [mul_nonneg hC hsq_nonneg]
  have hbound2 :
      ∑ v ∈ T.ntNodesAbove k', (Real.sqrt (T.nodeVal v.1 v.2 : ℝ))⁻¹ ≤
        (treeConst T.xmin / Real.sqrt (minChildFrac T.xmin)) *
          ((T.root : ℝ) / ((k' : ℝ) * Real.sqrt (k' : ℝ))) := by
    have hterm :
        ∑ v ∈ T.ntNodesAbove k', (Real.sqrt (T.nodeVal v.1 v.2 : ℝ))⁻¹ ≤
          ((k' : ℝ))⁻¹ * ∑ v ∈ T.ntNodesAbove k', Real.sqrt (T.nodeVal v.1 v.2 : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v hv ↦ ?_
      rcases Finset.mem_biUnion.mp hv with ⟨h, _, hv'⟩
      rcases Finset.mem_image.mp hv' with ⟨p, hp, rfl⟩
      have hgt : k' < T.nodeVal h p := (Finset.mem_filter.mp hp).2
      have hpos : (0 : ℝ) < (T.nodeVal h p : ℝ) := by exact_mod_cast (by omega : 0 < T.nodeVal h p)
      have hge : (k' : ℝ) ≤ (T.nodeVal h p : ℝ) := by exact_mod_cast (Nat.le_of_lt hgt)
      have hsq_pos : 0 < Real.sqrt (T.nodeVal h p : ℝ) := Real.sqrt_pos.mpr hpos
      have heq : (Real.sqrt (T.nodeVal h p : ℝ))⁻¹ =
          ((T.nodeVal h p : ℝ))⁻¹ * Real.sqrt (T.nodeVal h p : ℝ) := by
        have hmul : Real.sqrt (T.nodeVal h p : ℝ) * Real.sqrt (T.nodeVal h p : ℝ) =
            (T.nodeVal h p : ℝ) := Real.mul_self_sqrt (le_of_lt hpos)
        field_simp [ne_of_gt hsq_pos, ne_of_gt hpos]
        linarith
      rw [heq]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hk'_pos hge) (le_of_lt hsq_pos)
    calc
      ∑ v ∈ T.ntNodesAbove k', (Real.sqrt (T.nodeVal v.1 v.2 : ℝ))⁻¹
        ≤ ((k' : ℝ))⁻¹ * ∑ v ∈ T.ntNodesAbove k', Real.sqrt (T.nodeVal v.1 v.2 : ℝ) := hterm
      _ ≤ ((k' : ℝ))⁻¹ * ((treeConst T.xmin / Real.sqrt (minChildFrac T.xmin)) *
            ((T.root : ℝ) / Real.sqrt (k' : ℝ))) :=
          mul_le_mul_of_nonneg_left hbound1 (inv_nonneg.mpr (le_of_lt hk'_pos))
      _ = (treeConst T.xmin / Real.sqrt (minChildFrac T.xmin)) *
            ((T.root : ℝ) / ((k' : ℝ) * Real.sqrt (k' : ℝ))) := by ring
  exact ⟨hbound1, hbound2⟩

end BinarySumTree

/-! ### End-to-End Sandwich Test Variance and `O(k² ε⁻² s_min⁻⁶)` Runtime Complexity -/

/-- Measurement budget `m_v` allocated to a non-trivial node `v` under the Cauchy-Schwarz-optimal
`q = 1 / 2` schedule (`main.tex:175-190`, sharply repaired). -/
noncomputable def nodeMeasurements (T : BinarySumTree) (cVar ε smin : ℝ) (v : ℕ × ℕ) : ℕ :=
  Nat.ceil (2 * cVar * BinarySumTree.treeConst T.xmin * (T.root : ℝ) /
    (ε ^ 2 * smin ^ 6 * Real.sqrt (T.nodeVal v.1 v.2 : ℝ)))

/-- Measurement budget `m_leaf` allocated to the leaf Hadamard test estimating `θ₁`
(`main.tex:185`). -/
noncomputable def leafMeasurements (k : ℕ) (cHad ε : ℝ) : ℕ :=
  Nat.ceil (2 * cHad * (k : ℝ) ^ 2 / ε ^ 2)

/-- End-to-end variance and total `U`-application complexity theorem for the Sandwich test
(`main.tex:185-190`, Eq. 189):
on a product probability space of independent estimators (a leaf Hadamard estimator `Θ₁` of `θ₁`
with variance `≤ C_had / m_leaf` and independent Sandwich estimators `Ω_v` for each non-trivial
node `v ∈ ntNodes T` with variance `≤ C_var / (m_v s_min⁶)`), the optimal `q = 1 / 2` measurement
schedule guarantees simultaneously:
1. Total variance of the combined estimator `Θ_k = k Θ₁ - ∑_{v ∈ ntNodes T} (Ω_v - φ_v)` is at
   most `ε²`;
2. Total number of `U`-applications `T_tot = m_leaf + ∑_{v ∈ ntNodes T} k̂_v · m_v` is at most
   `C_tot * k² ε⁻² s_min⁻⁶ = O(k² ε⁻² s_min⁻⁶)` with an explicit constant depending only on
   `x_min`, `C_var`, and `C_had`. -/
theorem sandwichTest_variance_and_runtime (T : BinarySumTree)
    {ΩIdx : Option { v // v ∈ T.ntNodes } → Type*}
    [∀ i, MeasurableSpace (ΩIdx i)]
    (μ : ∀ i, Measure (ΩIdx i)) [∀ i, IsProbabilityMeasure (μ i)]
    {cVar cHad ε smin : ℝ}
    (hk : 1 ≤ T.root) (hcVar : 0 < cVar) (hcHad : 0 < cHad)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hs_pos : 0 < smin) (hs_le : smin ≤ 1)
    (φ : ℕ → ℕ → ℝ)
    (Θ₁ : ΩIdx none → ℝ) (hΘ₁_lp : MemLp Θ₁ 2 (μ none))
    (Ω : ∀ v : { v // v ∈ T.ntNodes }, ΩIdx (some v) → ℝ)
    (hΩ_lp : ∀ v, MemLp (Ω v) 2 (μ (some v)))
    (hVar_leaf : Var[Θ₁; μ none] ≤ cHad / (leafMeasurements T.root cHad ε : ℝ))
    (hVar_node : ∀ v : { v // v ∈ T.ntNodes },
      Var[Ω v; μ (some v)] ≤ cVar / ((nodeMeasurements T cVar ε smin v.1 : ℝ) * smin ^ 6)) :
    Var[fun ω : ∀ i, ΩIdx i ↦
          (T.root : ℝ) * Θ₁ (ω none) -
            ∑ v : { v // v ∈ T.ntNodes }, (Ω v (ω (some v)) - φ v.1.1 v.1.2);
        Measure.pi μ] ≤ ε ^ 2 ∧
      ((leafMeasurements T.root cHad ε : ℝ) +
          ∑ v ∈ T.ntNodes,
            (T.nodeVal v.1 v.2 : ℝ) * (nodeMeasurements T cVar ε smin v : ℝ)) ≤
        (2 * cHad + 2 * cVar * BinarySumTree.treeConst T.xmin ^ 2 +
            (1 + 2 / Real.log (1 / BinarySumTree.shrinkFactor T.xmin)) + 1) *
          ((T.root : ℝ) ^ 2 / (ε ^ 2 * smin ^ 6)) := by
  let ν : Measure (∀ i, ΩIdx i) := Measure.pi μ
  let k : ℝ := (T.root : ℝ)
  have hk_pos : 0 < k := by dsimp [k]; exact_mod_cast (by omega : 0 < T.root)
  have hk_ge1 : 1 ≤ k := by dsimp [k]; exact_mod_cast hk
  have hC_pos : 0 < BinarySumTree.treeConst T.xmin := BinarySumTree.treeConst_pos T.hxmin_pos
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
  have hs6_pos : 0 < smin ^ 6 := pow_pos hs_pos 6
  -- Step 1: Total variance via `variance_sum_pi`.
  let X : ∀ i : Option { v // v ∈ T.ntNodes }, ΩIdx i → ℝ
    | none => fun x ↦ k * Θ₁ x
    | some v => fun x ↦ -(Ω v x - φ v.1.1 v.1.2)
  have hX_lp : ∀ i, MemLp (X i) 2 (μ i) := by
    intro i
    cases i with
    | none => exact hΘ₁_lp.const_mul k
    | some v => exact ((hΩ_lp v).sub (memLp_const _)).neg
  have hcomb_eq :
      (fun ω : ∀ i, ΩIdx i ↦
          k * Θ₁ (ω none) -
            ∑ v : { v // v ∈ T.ntNodes }, (Ω v (ω (some v)) - φ v.1.1 v.1.2)) =
        ∑ i : Option { v // v ∈ T.ntNodes }, fun ω ↦ X i (ω i) := by
    ext ω
    rw [Finset.sum_apply, Fintype.sum_option]
    simp only [X, Finset.sum_neg_distrib]
    ring
  have hvar_split :
      Var[fun ω : ∀ i, ΩIdx i ↦
          k * Θ₁ (ω none) -
            ∑ v : { v // v ∈ T.ntNodes }, (Ω v (ω (some v)) - φ v.1.1 v.1.2); ν] =
        k ^ 2 * Var[Θ₁; μ none] +
          ∑ v : { v // v ∈ T.ntNodes }, Var[Ω v; μ (some v)] := by
    rw [hcomb_eq, variance_sum_pi hX_lp, Fintype.sum_option]
    congr 1
    · exact variance_const_mul k Θ₁ (μ none)
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      change Var[fun x ↦ -(Ω v x - φ v.1.1 v.1.2); μ (some v)] = Var[Ω v; μ (some v)]
      rw [variance_fun_neg, variance_sub_const (hΩ_lp v).aestronglyMeasurable]
  have hleaf_var : k ^ 2 * Var[Θ₁; μ none] ≤ ε ^ 2 / 2 := by
    have hm_pos : 0 < 2 * cHad * k ^ 2 / ε ^ 2 := by positivity
    have hceil : 2 * cHad * k ^ 2 / ε ^ 2 ≤ (leafMeasurements T.root cHad ε : ℝ) :=
      Nat.le_ceil _
    have hm_r_pos : 0 < (leafMeasurements T.root cHad ε : ℝ) := lt_of_lt_of_le hm_pos hceil
    have h1 : cHad / (leafMeasurements T.root cHad ε : ℝ) ≤ ε ^ 2 / (2 * k ^ 2) := by
      rw [div_le_div_iff₀ hm_r_pos (by positivity : 0 < 2 * k ^ 2)]
      have h2 := mul_le_mul_of_nonneg_left hceil (le_of_lt hε2_pos)
      have h3 : ε ^ 2 * (2 * cHad * k ^ 2 / ε ^ 2) = 2 * cHad * k ^ 2 :=
        mul_div_cancel₀ _ (ne_of_gt hε2_pos)
      nlinarith
    calc
      k ^ 2 * Var[Θ₁; μ none] ≤ k ^ 2 * (cHad / (leafMeasurements T.root cHad ε : ℝ)) :=
        mul_le_mul_of_nonneg_left hVar_leaf (sq_nonneg k)
      _ ≤ k ^ 2 * (ε ^ 2 / (2 * k ^ 2)) := mul_le_mul_of_nonneg_left h1 (sq_nonneg k)
      _ = ε ^ 2 / 2 := by field_simp [ne_of_gt hk_pos]
  have hnodes_var : ∑ v : { v // v ∈ T.ntNodes }, Var[Ω v; μ (some v)] ≤ ε ^ 2 / 2 := by
    have hnode_le (v : { v // v ∈ T.ntNodes }) :
        Var[Ω v; μ (some v)] ≤
          (ε ^ 2 / (2 * BinarySumTree.treeConst T.xmin * k)) *
            Real.sqrt (T.nodeVal v.1.1 v.1.2 : ℝ) := by
      rcases Finset.mem_biUnion.mp v.2 with ⟨h, _, hv'⟩
      rcases Finset.mem_image.mp hv' with ⟨p, hp, hv_eq⟩
      have hge2 : 2 ≤ T.nodeVal v.1.1 v.1.2 := by
        have hp2 := (Finset.mem_filter.mp hp).2
        rw [← hv_eq]; exact hp2
      have hval_pos : (0 : ℝ) < (T.nodeVal v.1.1 v.1.2 : ℝ) := by
        exact_mod_cast (by omega : 0 < T.nodeVal v.1.1 v.1.2)
      have hsq_pos : 0 < Real.sqrt (T.nodeVal v.1.1 v.1.2 : ℝ) := Real.sqrt_pos.mpr hval_pos
      have hbudget_pos :
          0 < 2 * cVar * BinarySumTree.treeConst T.xmin * k /
            (ε ^ 2 * smin ^ 6 * Real.sqrt (T.nodeVal v.1.1 v.1.2 : ℝ)) := by positivity
      have hceil :
          2 * cVar * BinarySumTree.treeConst T.xmin * k /
            (ε ^ 2 * smin ^ 6 * Real.sqrt (T.nodeVal v.1.1 v.1.2 : ℝ)) ≤
          (nodeMeasurements T cVar ε smin v.1 : ℝ) := Nat.le_ceil _
      have hm_pos : 0 < (nodeMeasurements T cVar ε smin v.1 : ℝ) :=
        lt_of_lt_of_le hbudget_pos hceil
      have h1 :
          cVar / ((nodeMeasurements T cVar ε smin v.1 : ℝ) * smin ^ 6) ≤
            (ε ^ 2 / (2 * BinarySumTree.treeConst T.xmin * k)) *
              Real.sqrt (T.nodeVal v.1.1 v.1.2 : ℝ) := by
        rw [div_mul_eq_mul_div,
          div_le_div_iff₀ (mul_pos hm_pos hs6_pos)
            (by positivity : 0 < 2 * BinarySumTree.treeConst T.xmin * k)]
        have hmul := mul_le_mul_of_nonneg_left hceil
          (by positivity : 0 ≤ ε ^ 2 * smin ^ 6 * Real.sqrt (T.nodeVal v.1.1 v.1.2 : ℝ))
        rw [mul_div_cancel₀ _ (by positivity)] at hmul
        nlinarith
      exact le_trans (hVar_node v) h1
    calc
      ∑ v : { v // v ∈ T.ntNodes }, Var[Ω v; μ (some v)]
        ≤ ∑ v : { v // v ∈ T.ntNodes },
            (ε ^ 2 / (2 * BinarySumTree.treeConst T.xmin * k)) *
              Real.sqrt (T.nodeVal v.1.1 v.1.2 : ℝ) :=
          Finset.sum_le_sum fun v _ ↦ hnode_le v
      _ = (ε ^ 2 / (2 * BinarySumTree.treeConst T.xmin * k)) *
            ∑ v ∈ T.ntNodes, Real.sqrt (T.nodeVal v.1 v.2 : ℝ) := by
          rw [← Finset.mul_sum]
          congr 1
          exact Finset.sum_coe_sort T.ntNodes (fun v ↦ Real.sqrt (T.nodeVal v.1 v.2 : ℝ))
      _ ≤ (ε ^ 2 / (2 * BinarySumTree.treeConst T.xmin * k)) *
            (BinarySumTree.treeConst T.xmin * k) :=
          mul_le_mul_of_nonneg_left T.sum_sqrt_ntNodes_le_mul_root (by positivity)
      _ = ε ^ 2 / 2 := by
          field_simp [ne_of_gt hC_pos, ne_of_gt hk_pos]
  have hvar_final :
      Var[fun ω : ∀ i, ΩIdx i ↦
          k * Θ₁ (ω none) -
            ∑ v : { v // v ∈ T.ntNodes }, (Ω v (ω (some v)) - φ v.1.1 v.1.2); ν] ≤ ε ^ 2 := by
    rw [hvar_split]; linarith
  -- Step 2: Total `U`-application runtime complexity bound.
  have hεs_le1 : ε ^ 2 * smin ^ 6 ≤ 1 := by
    have hε2_le : ε ^ 2 ≤ 1 := by nlinarith
    have hs6_le : smin ^ 6 ≤ 1 := pow_le_one₀ (le_of_lt hs_pos) hs_le
    nlinarith
  have hk2_scale : k ^ 2 ≤ k ^ 2 / (ε ^ 2 * smin ^ 6) := by
    rw [le_div_iff₀ (mul_pos hε2_pos hs6_pos)]
    nlinarith [sq_nonneg k]
  have hleaf_cost :
      (leafMeasurements T.root cHad ε : ℝ) ≤
        (2 * cHad + 1) * (k ^ 2 / (ε ^ 2 * smin ^ 6)) := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * cHad * k ^ 2 / ε ^ 2)
    have h1 : 2 * cHad * k ^ 2 / ε ^ 2 ≤ 2 * cHad * (k ^ 2 / (ε ^ 2 * smin ^ 6)) := by
      have hs6_le : smin ^ 6 ≤ 1 := pow_le_one₀ (le_of_lt hs_pos) hs_le
      rw [show 2 * cHad * (k ^ 2 / (ε ^ 2 * smin ^ 6)) =
          (2 * cHad * k ^ 2 / ε ^ 2) / smin ^ 6 by ring]
      exact (le_div_iff₀ hs6_pos).mpr
        (by nlinarith [show 0 ≤ 2 * cHad * k ^ 2 / ε ^ 2 by positivity])
    have h2 : (1 : ℝ) ≤ k ^ 2 / (ε ^ 2 * smin ^ 6) := le_trans (by nlinarith) hk2_scale
    change (Nat.ceil (2 * cHad * k ^ 2 / ε ^ 2) : ℝ) ≤ _
    linarith
  have hnode_ceil_split :
      ∑ v ∈ T.ntNodes, (T.nodeVal v.1 v.2 : ℝ) * (nodeMeasurements T cVar ε smin v : ℝ) ≤
        (2 * cVar * BinarySumTree.treeConst T.xmin * k / (ε ^ 2 * smin ^ 6)) *
            (∑ v ∈ T.ntNodes, Real.sqrt (T.nodeVal v.1 v.2 : ℝ)) +
          ∑ v ∈ T.ntNodes, (T.nodeVal v.1 v.2 : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v hv ↦ ?_
    rcases Finset.mem_biUnion.mp hv with ⟨h, _, hv'⟩
    rcases Finset.mem_image.mp hv' with ⟨p, hp, rfl⟩
    have hge2 : 2 ≤ T.nodeVal h p := (Finset.mem_filter.mp hp).2
    have hval_pos : (0 : ℝ) < (T.nodeVal h p : ℝ) := by
      exact_mod_cast (by omega : 0 < T.nodeVal h p)
    have hsq_pos : 0 < Real.sqrt (T.nodeVal h p : ℝ) := Real.sqrt_pos.mpr hval_pos
    have hlt := Nat.ceil_lt_add_one
      (by positivity : 0 ≤ 2 * cVar * BinarySumTree.treeConst T.xmin * k /
        (ε ^ 2 * smin ^ 6 * Real.sqrt (T.nodeVal h p : ℝ)))
    have hmul :
        (T.nodeVal h p : ℝ) *
          (2 * cVar * BinarySumTree.treeConst T.xmin * k /
            (ε ^ 2 * smin ^ 6 * Real.sqrt (T.nodeVal h p : ℝ))) =
        (2 * cVar * BinarySumTree.treeConst T.xmin * k / (ε ^ 2 * smin ^ 6)) *
          Real.sqrt (T.nodeVal h p : ℝ) := by
      have hsq_eq : Real.sqrt (T.nodeVal h p : ℝ) * Real.sqrt (T.nodeVal h p : ℝ) =
          (T.nodeVal h p : ℝ) := Real.mul_self_sqrt (le_of_lt hval_pos)
      field_simp [ne_of_gt hε2_pos, ne_of_gt hs6_pos, ne_of_gt hsq_pos]
      nlinarith
    have hle_m : (nodeMeasurements T cVar ε smin (h, p) : ℝ) ≤
        2 * cVar * BinarySumTree.treeConst T.xmin * k /
          (ε ^ 2 * smin ^ 6 * Real.sqrt (T.nodeVal h p : ℝ)) + 1 := le_of_lt hlt
    have hle_prod := mul_le_mul_of_nonneg_left hle_m (le_of_lt hval_pos)
    linarith
  have hsum_val_le :
      ∑ v ∈ T.ntNodes, (T.nodeVal v.1 v.2 : ℝ) ≤
        (1 + 2 / Real.log (1 / BinarySumTree.shrinkFactor T.xmin)) * k ^ 2 := by
    have hle_kh : ∑ v ∈ T.ntNodes, (T.nodeVal v.1 v.2 : ℝ) ≤ (T.hMax : ℝ) * k := by
      rw [T.sum_ntNodes]
      calc
        ∑ h ∈ Finset.range T.hMax,
            ∑ p ∈ (Finset.range (2 ^ h)).filter (fun p ↦ 2 ≤ T.nodeVal h p),
              (T.nodeVal h p : ℝ)
          ≤ ∑ h ∈ Finset.range T.hMax, ∑ p ∈ Finset.range (2 ^ h), (T.nodeVal h p : ℝ) :=
            Finset.sum_le_sum fun h _ ↦
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ ↦ Nat.cast_nonneg _
        _ = ∑ _h ∈ Finset.range T.hMax, k := by
            refine Finset.sum_congr rfl fun h _ ↦ ?_
            dsimp [k]
            exact_mod_cast T.sum_nodeVal_eq_root h
        _ = (T.hMax : ℝ) * k := by simp
    set ρ : ℝ := BinarySumTree.shrinkFactor T.xmin
    have hρ_pos : 0 < ρ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hρ_lt : ρ < 1 := max_lt (by linarith [T.hxmin_pos]) (by norm_num)
    have hlog_pos : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ_pos).mpr hρ_lt)
    have hh_le : (T.hMax : ℝ) ≤ (1 + 2 / Real.log (1 / ρ)) * k := by
      have h1 : (T.hMax : ℝ) ≤
          (Nat.ceil (Real.log k / Real.log (1 / ρ)) : ℝ) + 1 := by
        exact_mod_cast T.hMax_le_log_bound hk
      have h2 : (Nat.ceil (Real.log k / Real.log (1 / ρ)) : ℝ) <
          Real.log k / Real.log (1 / ρ) + 1 :=
        Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hk_ge1) (le_of_lt hlog_pos))
      have hlog_le : Real.log k ≤ k := le_trans (Real.log_le_sub_one_of_pos hk_pos) (by linarith)
      have hdiv_le : Real.log k / Real.log (1 / ρ) ≤ k / Real.log (1 / ρ) :=
        div_le_div_of_nonneg_right hlog_le (le_of_lt hlog_pos)
      have hρ_ge : (2 / 3 : ℝ) ≤ ρ := le_max_right _ _
      have hinv_le : 1 / ρ ≤ 3 / 2 := by
        rw [div_le_div_iff₀ hρ_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hlog_le_half : Real.log (1 / ρ) ≤ 1 / 2 := by
        have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / ρ)
        linarith
      have h1_le_inv : 1 ≤ 1 / Real.log (1 / ρ) := by
        rw [le_div_iff₀ hlog_pos]
        linarith
      have h2_bound : k / Real.log (1 / ρ) + 2 ≤ (1 + 2 / Real.log (1 / ρ)) * k := by
        have hstep : 1 ≤ (1 / Real.log (1 / ρ)) * k := by nlinarith
        have hrew : (1 + 2 / Real.log (1 / ρ)) * k =
            k + k / Real.log (1 / ρ) + (1 / Real.log (1 / ρ)) * k := by
          ring
        linarith
      linarith
    calc
      ∑ v ∈ T.ntNodes, (T.nodeVal v.1 v.2 : ℝ) ≤ (T.hMax : ℝ) * k := hle_kh
      _ ≤ ((1 + 2 / Real.log (1 / ρ)) * k) * k :=
          mul_le_mul_of_nonneg_right hh_le (le_of_lt hk_pos)
      _ = (1 + 2 / Real.log (1 / ρ)) * k ^ 2 := by ring
  have hmain_term :
      (2 * cVar * BinarySumTree.treeConst T.xmin * k / (ε ^ 2 * smin ^ 6)) *
          (∑ v ∈ T.ntNodes, Real.sqrt (T.nodeVal v.1 v.2 : ℝ)) ≤
        (2 * cVar * BinarySumTree.treeConst T.xmin ^ 2) * (k ^ 2 / (ε ^ 2 * smin ^ 6)) := by
    calc
      (2 * cVar * BinarySumTree.treeConst T.xmin * k / (ε ^ 2 * smin ^ 6)) *
          (∑ v ∈ T.ntNodes, Real.sqrt (T.nodeVal v.1 v.2 : ℝ))
        ≤ (2 * cVar * BinarySumTree.treeConst T.xmin * k / (ε ^ 2 * smin ^ 6)) *
            (BinarySumTree.treeConst T.xmin * k) :=
          mul_le_mul_of_nonneg_left T.sum_sqrt_ntNodes_le_mul_root (by positivity)
      _ = (2 * cVar * BinarySumTree.treeConst T.xmin ^ 2) * (k ^ 2 / (ε ^ 2 * smin ^ 6)) := by ring
  have hconst_nonneg : 0 ≤ 1 + 2 / Real.log (1 / BinarySumTree.shrinkFactor T.xmin) := by
    have hρ_pos : 0 < BinarySumTree.shrinkFactor T.xmin :=
      lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hρ_lt : BinarySumTree.shrinkFactor T.xmin < 1 :=
      max_lt (by linarith [T.hxmin_pos]) (by norm_num)
    have hlog_pos : 0 < Real.log (1 / BinarySumTree.shrinkFactor T.xmin) :=
      Real.log_pos ((one_lt_div hρ_pos).mpr hρ_lt)
    positivity
  have hsum_val_scaled :
      ∑ v ∈ T.ntNodes, (T.nodeVal v.1 v.2 : ℝ) ≤
        (1 + 2 / Real.log (1 / BinarySumTree.shrinkFactor T.xmin)) *
          (k ^ 2 / (ε ^ 2 * smin ^ 6)) :=
    le_trans hsum_val_le (mul_le_mul_of_nonneg_left hk2_scale hconst_nonneg)
  refine ⟨hvar_final, ?_⟩
  linarith

end Papers.arxiv_2507_23716

end
