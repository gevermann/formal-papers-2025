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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2507_23716.BinarySumTree
public import Papers.arxiv_2507_23716.CircuitDepth
public import Papers.arxiv_2507_23716.MultiLayer

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Source Formalization-Note Counterexamples and Non-Degenerate Joint Witnesses

This module supplies two collections of public, `sorry`-free theorems proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) for Avatar Tulsi, *"Sandwich test for Quantum
Phase Estimation"* (`arXiv:2507.23716`):

1. **Counterexamples backing `README.md` `## Formalization Notes`** for every local discrepancy
   discovered in compiled `main.tex` (all paired with sharp repairs
   proved in `BinarySumTree.lean`):
   * `eq_doublesum_plus_sign_counterexample` (`main.tex:169`, Eq. `doublesum` `+` vs `-` sign).
   * `xybounds_strict_counterexample` (`main.tex:150`, Eq. `xybounds` boundary `y = y_max`) and
     `nodeVal_shrink_ymax_counterexample` (`main.tex:156, 179`, ceiling overshoot at `k = 3`).
   * `geometric_variance_bound_gt_one` and `geometric_variance_bound_q_eq_one` (`main.tex:179`,
     `(1 - y_max^{q-1})⁻¹ > 1` for `q > 1` and singular at `q = 1`).
   * `author_q_gt_one_runtime_superquadratic` and `author_q_eq_one_runtime_superquadratic`
     (`main.tex:175-186`, Eq. 183: `q ≥ 1` measurement allocation fails to achieve
     `O(k² s_min⁻⁶)`, repaired by `q = 1 / 2` in `sandwichTest_variance_and_runtime`).
   * `truncated_leaf_quadratic_speedup_counterexample` (`main.tex:198`: Cauchy-Schwarz lower bound
     proving that truncating leaves at `k'` reduces `U`-applications by at most `Θ(k')`, not
     `Θ((k')²)`, while measurement count reduces by `Θ((k')²)`).

2. **Unconditional non-degenerate intended-domain joint-hypothesis witnesses**:
   A concrete 2-qubit quantum system on `Cslib.Quantum.Qubits 2` (`W = H ⊗ H`,
   `U = diag(1, 1, 1, i)`, `|ψ⟩ = |++⟩`, non-power-of-2 unbalanced tree `k = 5, x_min = 1/3`)
   jointly satisfying the hypotheses of all main definitions and theorems across `Sprotis`,
   `SandwichTest`, `BinarySumTree`, `CircuitDepth`, and `MultiLayer`.
-/

public section

namespace Papers.arxiv_2507_23716

open Cslib.Quantum
open scoped InnerProductSpace

/-! ### Part 1: Canonical Balanced Binary Sum Tree and Counterexamples (`## Formalization Notes`) -/

/-- The canonical balanced binary sum tree of height `H` with root `2^H` and split ratios
`x_h^p = y_h^p = 1 / 2`. -/
noncomputable def balancedTree (H : ℕ) : BinarySumTree where
  root := 2 ^ H
  xmin := 1 / 2
  hxmin_pos := by norm_num
  hxmin_le := le_refl _
  splitX := fun _ _ ↦ 1 / 2
  hx_lo := fun _ _ ↦ le_refl _
  hx_hi := fun _ _ ↦ le_refl _

/-- Exact node values of `balancedTree H`: for every `h ≤ H` and `p < 2^h`,
`nodeVal h p = 2 ^ (H - h)`. -/
theorem balancedTree_nodeVal (H : ℕ) :
    ∀ h ≤ H, ∀ p < 2 ^ h, (balancedTree H).nodeVal h p = 2 ^ (H - h) := by
  intro h
  induction h with
  | zero =>
    intro _ p hp
    have hp0 : p = 0 := by omega
    subst hp0
    simp [balancedTree]
  | succ h ih =>
    intro hh p hp
    have hdiv : p / 2 < 2 ^ h := by
      have : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ']
      omega
    have hpar := ih (by omega) (p / 2) hdiv
    have hpow : 2 ^ (H - h) = 2 * 2 ^ (H - (h + 1)) := by
      have hsub : H - h = (H - (h + 1)) + 1 := by omega
      rw [hsub, pow_succ']
    have hhalf : (1 / 2 : ℝ) * ((2 ^ (H - h) : ℕ) : ℝ) = ((2 ^ (H - (h + 1)) : ℕ) : ℝ) := by
      rw [hpow, Nat.cast_mul, Nat.cast_ofNat]
      ring
    have hp_cases : p = 2 * (p / 2) ∨ p = 2 * (p / 2) + 1 := by omega
    rcases hp_cases with hp' | hp'
    · rw [hp', BinarySumTree.nodeVal_left, hpar]
      change Nat.ceil ((1 / 2 : ℝ) * ((2 ^ (H - h) : ℕ) : ℝ)) = 2 ^ (H - (h + 1))
      rw [hhalf, Nat.ceil_natCast]
    · rw [hp', BinarySumTree.nodeVal_right, hpar]
      have hy : (balancedTree H).splitY h (p / 2) = 1 / 2 := by
        have hxy := (balancedTree H).splitX_add_splitY h (p / 2)
        have hx : (balancedTree H).splitX h (p / 2) = 1 / 2 := rfl
        linarith
      rw [hy, hhalf, Nat.floor_natCast]

/-- Exact height of `balancedTree H`: `(balancedTree H).hMax = H`. -/
theorem balancedTree_hMax (H : ℕ) : (balancedTree H).hMax = H := by
  have hall : ∀ p : ℕ, (balancedTree H).nodeVal H p ≤ 1 := by
    intro p
    by_cases hp : p < 2 ^ H
    · rw [balancedTree_nodeVal H H (le_refl H) p hp, Nat.sub_self, pow_zero]
    · have hzero : ∀ d q, 2 ^ d ≤ q → (balancedTree H).nodeVal d q = 0 := by
        intro d
        induction d with
        | zero =>
          intro q hq
          cases q with
          | zero => simp at hq
          | succ m => exact (balancedTree H).nodeVal_zero_succ m
        | succ d ihd =>
          intro q hq
          have hdiv : 2 ^ d ≤ q / 2 := by
            have : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ']
            omega
          have hpar := ihd (q / 2) hdiv
          have hch := (balancedTree H).nodeVal_children_of_eq_zero hpar
          have hq' : q = 2 * (q / 2) ∨ q = 2 * (q / 2) + 1 := by omega
          rcases hq' with hq' | hq'
          · rw [hq']; exact hch.1
          · rw [hq']; exact hch.2
      rw [hzero H p (Nat.le_of_not_lt hp)]
      exact Nat.zero_le 1
  have hle : (balancedTree H).hMax ≤ H := (balancedTree H).hMax_le_of_all_le_one hall
  have hge : H ≤ (balancedTree H).hMax := by
    by_contra hlt
    have hlt' : (balancedTree H).hMax < H := Nat.lt_of_not_ge hlt
    have hv := balancedTree_nodeVal H (balancedTree H).hMax (le_of_lt hlt') 0
      (pow_pos (by norm_num) _)
    have hle1 := (balancedTree H).nodeVal_hMax_le_one 0
    have hge2 : 2 ≤ 2 ^ (H - (balancedTree H).hMax) := by
      have hpos : 1 ≤ H - (balancedTree H).hMax := by omega
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (H - (balancedTree H).hMax) := Nat.pow_le_pow_right (by norm_num) hpos
    omega
  omega

/-- Exact level-sum rewriting over `ntNodes (balancedTree H)`. -/
private theorem balancedTree_sum_ntNodes (H : ℕ) (f : ℕ → ℝ) :
    ∑ v ∈ (balancedTree H).ntNodes, f ((balancedTree H).nodeVal v.1 v.2) =
      ∑ h ∈ Finset.range H, (2 ^ h : ℝ) * f (2 ^ (H - h)) := by
  rw [(balancedTree H).sum_ntNodes, balancedTree_hMax]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  have hh_lt : h < H := Finset.mem_range.mp hh
  have hfilt :
      (Finset.range (2 ^ h)).filter (fun p ↦ 2 ≤ (balancedTree H).nodeVal h p) =
        Finset.range (2 ^ h) := by
    rw [Finset.filter_eq_self]
    intro p hp
    rw [balancedTree_nodeVal H h (le_of_lt hh_lt) p (Finset.mem_range.mp hp)]
    have hpos : 1 ≤ H - h := by omega
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (H - h) := Nat.pow_le_pow_right (by norm_num) hpos
  rw [hfilt]
  have hterm :
      ∑ p ∈ Finset.range (2 ^ h), f ((balancedTree H).nodeVal h p) =
        ∑ _p ∈ Finset.range (2 ^ h), f (2 ^ (H - h)) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [balancedTree_nodeVal H h (le_of_lt hh_lt) p (Finset.mem_range.mp hp)]
  rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Counterexample 1 (`main.tex:169`, Eq. `doublesum` sign discrepancy):
On `balancedTree 1` (root `k = 2`), with `θ 0 = 0`, `θ 1 = 1`, `θ 2 = 0`, and `φ = 0`, the
recursion Eq. (164) gives `ω_0^0 = θ 1 + θ 1 - θ 2 + 0 = 2`. Literal Eq. `doublesum` with `+ ω`
evaluates to `2 * 1 + 2 = 4 ≠ 0 = θ 2`, whereas the repaired sign `- (ω - φ)` in
`BinarySumTree.theta_root_eq_telescoping` evaluates to `2 * 1 - 2 = 0 = θ 2`. -/
theorem eq_doublesum_plus_sign_counterexample :
    ∃ (T : BinarySumTree) (θ : ℕ → ℝ) (φ : ℕ → ℕ → ℝ),
      θ 0 = 0 ∧
      (T.root : ℝ) * θ 1 +
          ∑ v ∈ T.ntNodes,
            (sandwichOmega (θ (T.nodeVal (v.1 + 1) (2 * v.2)))
              (θ (T.nodeVal (v.1 + 1) (2 * v.2 + 1)))
              (θ (T.nodeVal v.1 v.2)) (φ v.1 v.2) - φ v.1 v.2) ≠
        θ T.root := by
  refine ⟨balancedTree 1, fun n ↦ if n = 1 then 1 else 0, fun _ _ ↦ 0, rfl, ?_⟩
  have hnt : (balancedTree 1).ntNodes = {(0, 0)} := by
    ext ⟨h, p⟩
    rw [BinarySumTree.mem_ntNodes_iff, balancedTree_hMax, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hh, hp, _⟩
      have hh0 : h = 0 := by omega
      subst hh0
      have hp0 : p = 0 := by simp at hp; omega
      exact ⟨rfl, hp0⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨by norm_num, by norm_num, by simp [balancedTree]⟩
  rw [hnt, Finset.sum_singleton, sandwichOmega_sub_phi]
  have h00 : (balancedTree 1).nodeVal 0 0 = 2 := by simp [balancedTree]
  have h10 : (balancedTree 1).nodeVal 1 0 = 1 :=
    balancedTree_nodeVal 1 1 (le_refl 1) 0 (by norm_num)
  have h11 : (balancedTree 1).nodeVal 1 1 = 1 :=
    balancedTree_nodeVal 1 1 (le_refl 1) 1 (by norm_num)
  dsimp only
  rw [h00, h10, h11]
  simp only [balancedTree]
  norm_num

/-- Counterexample 2a (`main.tex:150`, Eq. `xybounds` strict-inequality boundary):
Whenever `x = x_min` and `x + y = 1`, we have `y = 1 - x_min = y_max`, refuting strict
`y < y_max`. -/
theorem xybounds_strict_counterexample (xmin : ℝ) :
    let x := xmin
    let y := 1 - xmin
    let ymax := 1 - xmin
    x + y = 1 ∧ xmin ≤ x ∧ ¬(y < ymax) := by
  exact ⟨by ring, le_refl _, lt_irrefl _⟩

/-- Counterexample 2b (`main.tex:156, 179`, ceiling overshoot of `y_max`):
For `k = 3`, `x_min = 2 / 5` (`y_max = 3 / 5`), and `x_0^0 = 9 / 20 ∈ [2/5, 1/2]`,
the left child `k̂_1^0 = ⌈(9/20) · 3⌉ = 2` satisfies `γ_1^0 = 2 / 3 > 3 / 5 = y_max^1`,
refuting `max_p γ_{h'}^p = y_max^{h'}` (repaired by `shrinkFactor T.xmin = max (1 - x_min) (2/3)`
in `BinarySumTree.nodeVal_children_ratio_bounds`). -/
theorem nodeVal_shrink_ymax_counterexample :
    ∃ T : BinarySumTree,
      T.root = 3 ∧ T.xmin = 2 / 5 ∧
        T.ymax ^ 1 < (T.nodeVal 1 0 : ℝ) / (T.root : ℝ) := by
  let T : BinarySumTree :=
    { root := 3
      xmin := 2 / 5
      hxmin_pos := by norm_num
      hxmin_le := by norm_num
      splitX := fun _ _ ↦ 9 / 20
      hx_lo := fun _ _ ↦ by norm_num
      hx_hi := fun _ _ ↦ by norm_num }
  refine ⟨T, rfl, rfl, ?_⟩
  have hval : T.nodeVal 1 0 = 2 := by
    rw [show (0 : ℕ) = 2 * 0 from rfl, BinarySumTree.nodeVal_left, BinarySumTree.nodeVal_zero_zero]
    change Nat.ceil ((9 / 20 : ℝ) * (3 : ℝ)) = 2
    have h1 : 1 < (9 / 20 : ℝ) * 3 := by norm_num
    have h2 : (9 / 20 : ℝ) * 3 ≤ 2 := by norm_num
    have hc1 : 2 ≤ Nat.ceil ((9 / 20 : ℝ) * 3) := by
      by_contra hlt
      have hle1 : Nat.ceil ((9 / 20 : ℝ) * 3) ≤ 1 := by omega
      have := Nat.ceil_le.mp hle1
      norm_num at this
    have hc2 : Nat.ceil ((9 / 20 : ℝ) * 3) ≤ 2 := Nat.ceil_le.mpr (by norm_num)
    omega
  rw [hval, BinarySumTree.ymax_eq]
  simp only [T]
  norm_num

/-- Counterexample 3a (`main.tex:179`, geometric variance bound `(1 - y_max^{q-1})⁻¹ ≤ 1`):
For every `y_max ∈ (0, 1)` and every `q > 1`, `(1 - y_max^{q-1})⁻¹ > 1` (strictly greater than
`1`, never `≤ 1`). -/
theorem geometric_variance_bound_gt_one {ymax q : ℝ}
    (hy0 : 0 < ymax) (hy1 : ymax < 1) (hq : 1 < q) :
    1 < (1 - ymax ^ (q - 1))⁻¹ := by
  have hq0 : 0 < q - 1 := by linarith
  have hr_pos : 0 < ymax ^ (q - 1) := Real.rpow_pos_of_pos hy0 (q - 1)
  have hr_lt : ymax ^ (q - 1) < 1 := Real.rpow_lt_one (le_of_lt hy0) hy1 hq0
  have hden_pos : 0 < 1 - ymax ^ (q - 1) := by linarith
  have hden_lt : 1 - ymax ^ (q - 1) < 1 := by linarith
  exact (one_lt_inv₀ hden_pos).mpr hden_lt

/-- Counterexample 3b (`main.tex:179`, singularity at `q = 1`):
At `q = 1`, `1 - y_max^{q - 1} = 0`, so the geometric-series denominator vanishes. -/
theorem geometric_variance_bound_q_eq_one (ymax : ℝ) :
    1 - ymax ^ ((1 : ℝ) - 1) = 0 := by
  simp

/-- Exact `U`-application cost of the paper's `q`-allocation (`M = c k^q`,
`m_v = M s_min⁻⁶ / k̂_v^q`, `cost_v = k̂_v m_v`) on `balancedTree H` (`main.tex:175-186`). -/
theorem balancedTree_author_q_cost (H : ℕ) {q c smin : ℝ} (hq : 1 < q) :
    ∑ v ∈ (balancedTree H).ntNodes,
        ((balancedTree H).nodeVal v.1 v.2 : ℝ) *
          (c * ((balancedTree H).root : ℝ) ^ q * smin⁻¹ ^ 6 /
            ((balancedTree H).nodeVal v.1 v.2 : ℝ) ^ q) =
      c * smin⁻¹ ^ 6 * ((2 ^ H : ℕ) : ℝ) *
        ((((2 ^ H : ℕ) : ℝ) ^ q - 1) / ((2 : ℝ) ^ q - 1)) := by
  have hrew :
      ∑ v ∈ (balancedTree H).ntNodes,
          ((balancedTree H).nodeVal v.1 v.2 : ℝ) *
            (c * ((balancedTree H).root : ℝ) ^ q * smin⁻¹ ^ 6 /
              ((balancedTree H).nodeVal v.1 v.2 : ℝ) ^ q) =
        ∑ h ∈ Finset.range H,
          (2 ^ h : ℝ) *
            (((2 ^ (H - h) : ℕ) : ℝ) *
              (c * ((2 ^ H : ℕ) : ℝ) ^ q * smin⁻¹ ^ 6 / ((2 ^ (H - h) : ℕ) : ℝ) ^ q)) :=
    balancedTree_sum_ntNodes H fun m ↦
      (m : ℝ) * (c * ((balancedTree H).root : ℝ) ^ q * smin⁻¹ ^ 6 / (m : ℝ) ^ q)
  rw [hrew]
  have hterm (h : ℕ) (hh : h ∈ Finset.range H) :
      (2 ^ h : ℝ) *
          (((2 ^ (H - h) : ℕ) : ℝ) *
            (c * ((2 ^ H : ℕ) : ℝ) ^ q * smin⁻¹ ^ 6 / ((2 ^ (H - h) : ℕ) : ℝ) ^ q)) =
        (c * smin⁻¹ ^ 6 * ((2 ^ H : ℕ) : ℝ)) * ((2 : ℝ) ^ q) ^ h := by
    have hh_lt : h < H := Finset.mem_range.mp hh
    have hsplit : (2 : ℝ) ^ h * ((2 ^ (H - h) : ℕ) : ℝ) = ((2 ^ H : ℕ) : ℝ) := by
      push_cast
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hh_lt)]
    have hpow_div :
        ((2 ^ H : ℕ) : ℝ) ^ q / ((2 ^ (H - h) : ℕ) : ℝ) ^ q = ((2 : ℝ) ^ q) ^ h := by
      have hpos : (0 : ℝ) < ((2 ^ (H - h) : ℕ) : ℝ) := by positivity
      have hdiv : ((2 ^ H : ℕ) : ℝ) / ((2 ^ (H - h) : ℕ) : ℝ) = (2 : ℝ) ^ h := by
        rw [div_eq_iff (ne_of_gt hpos)]
        linarith [hsplit]
      rw [← Real.div_rpow (by positivity) (le_of_lt hpos), hdiv,
        ← Real.rpow_natCast ((2 : ℝ) ^ q) h, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast (2 : ℝ) h, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
    calc
      (2 ^ h : ℝ) *
          (((2 ^ (H - h) : ℕ) : ℝ) *
            (c * ((2 ^ H : ℕ) : ℝ) ^ q * smin⁻¹ ^ 6 / ((2 ^ (H - h) : ℕ) : ℝ) ^ q))
        = c * smin⁻¹ ^ 6 * ((2 ^ h : ℝ) * ((2 ^ (H - h) : ℕ) : ℝ)) *
            (((2 ^ H : ℕ) : ℝ) ^ q / ((2 ^ (H - h) : ℕ) : ℝ) ^ q) := by ring
      _ = c * smin⁻¹ ^ 6 * ((2 ^ H : ℕ) : ℝ) * ((2 : ℝ) ^ q) ^ h := by rw [hsplit, hpow_div]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hr_gt : (1 : ℝ) < (2 : ℝ) ^ q := by
    have h1 : (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := by simp
    rw [h1]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hgeom : ∑ h ∈ Finset.range H, ((2 : ℝ) ^ q) ^ h =
      (((2 : ℝ) ^ q) ^ H - 1) / ((2 : ℝ) ^ q - 1) := by
    rw [geom_sum_eq (ne_of_gt hr_gt)]
  have hrpow : ((2 : ℝ) ^ q) ^ H = ((2 ^ H : ℕ) : ℝ) ^ q := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ q) H, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    push_cast
    rfl
  rw [hgeom, hrpow]

/-- Counterexample 4a (`main.tex:175-186`, Eq. 183):
For EVERY `q > 1`, `c > 0`, `s_min > 0`, and EVERY candidate asymptotic constant `B : ℝ`, there
exists `H ≥ 1` (`k = 2^H`) such that the paper's `q`-allocation (`M = c k^q`) has total
`U`-application cost strictly greater than `B · k² s_min⁻⁶` (it grows as `Θ(k^{1+q} s_min⁻⁶)`). -/
theorem author_q_gt_one_runtime_superquadratic {q c smin : ℝ} (B : ℝ)
    (hq : 1 < q) (hc : 0 < c) (hs : 0 < smin) :
    ∃ H : ℕ, 1 ≤ H ∧
      B * ((balancedTree H).root : ℝ) ^ 2 * smin⁻¹ ^ 6 <
        ∑ v ∈ (balancedTree H).ntNodes,
          ((balancedTree H).nodeVal v.1 v.2 : ℝ) *
            (c * ((balancedTree H).root : ℝ) ^ q * smin⁻¹ ^ 6 /
              ((balancedTree H).nodeVal v.1 v.2 : ℝ) ^ q) := by
  have hr_gt : (1 : ℝ) < (2 : ℝ) ^ q := by
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hq1 : 0 < q - 1 := by linarith
  have ha_gt : (1 : ℝ) < (2 : ℝ) ^ (q - 1) := by
    calc
      (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
      _ < (2 : ℝ) ^ (q - 1) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hq1
  have hlim : Filter.Tendsto (fun H : ℕ ↦ ((2 : ℝ) ^ (q - 1)) ^ H) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt ha_gt
  set target : ℝ := 2 * B * ((2 : ℝ) ^ q - 1) / c + 2
  obtain ⟨H₀, hH₀⟩ := Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp hlim) target)
  let H : ℕ := max H₀ 1
  refine ⟨H, le_max_right _ _, ?_⟩
  rw [balancedTree_author_q_cost H hq]
  have hH_big : target ≤ ((2 : ℝ) ^ (q - 1)) ^ H := hH₀ H (le_max_left _ _)
  have hk_pos : (0 : ℝ) < ((2 ^ H : ℕ) : ℝ) := by positivity
  have hs6_pos : 0 < smin⁻¹ ^ 6 := by positivity
  have hkq_gt2 : (2 : ℝ) ≤ ((2 ^ H : ℕ) : ℝ) ^ q := by
    have h1 : (2 : ℝ) ≤ ((2 ^ H : ℕ) : ℝ) := by
      have hH1 : 1 ≤ H := le_max_right _ _
      exact_mod_cast (calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ H := Nat.pow_le_pow_right (by norm_num) hH1)
    calc
      (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ ((2 ^ H : ℕ) : ℝ) ^ (1 : ℝ) := by simpa using h1
      _ ≤ ((2 ^ H : ℕ) : ℝ) ^ q := Real.rpow_le_rpow_of_exponent_le (by linarith) (le_of_lt hq)
  have hkq_sub : ((2 ^ H : ℕ) : ℝ) ^ q / 2 ≤ ((2 ^ H : ℕ) : ℝ) ^ q - 1 := by linarith
  have hkq_div : ((2 ^ H : ℕ) : ℝ) ^ q = ((2 ^ H : ℕ) : ℝ) * ((2 : ℝ) ^ (q - 1)) ^ H := by
    have h1 : ((2 : ℝ) ^ (q - 1)) ^ H = ((2 ^ H : ℕ) : ℝ) ^ (q - 1) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (q - 1)) H,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      push_cast; rfl
    rw [h1, ← Real.rpow_one_add' (le_of_lt hk_pos) (by linarith)]
    congr 1; ring
  have hden_pos : 0 < (2 : ℝ) ^ q - 1 := by linarith
  have hmain : B * ((2 ^ H : ℕ) : ℝ) < c * ((((2 ^ H : ℕ) : ℝ) ^ q - 1) / ((2 : ℝ) ^ q - 1)) := by
    have hstep1 : 2 * B * ((2 : ℝ) ^ q - 1) / c < ((2 : ℝ) ^ (q - 1)) ^ H := by
      simp only [target] at hH_big; linarith
    have hstep2 : 2 * B * ((2 : ℝ) ^ q - 1) < c * ((2 : ℝ) ^ (q - 1)) ^ H := by
      have := (div_lt_iff₀ hc).mp hstep1
      linarith
    have hstep3 : B * ((2 : ℝ) ^ q - 1) * ((2 ^ H : ℕ) : ℝ) <
        c * (((2 ^ H : ℕ) : ℝ) ^ q / 2) := by
      rw [hkq_div]; nlinarith
    have hstep4 : B * ((2 : ℝ) ^ q - 1) * ((2 ^ H : ℕ) : ℝ) <
        c * (((2 ^ H : ℕ) : ℝ) ^ q - 1) := by nlinarith
    rw [← mul_div_assoc, lt_div_iff₀ hden_pos]
    nlinarith
  change B * ((2 ^ H : ℕ) : ℝ) ^ 2 * smin⁻¹ ^ 6 < _
  have hmul := mul_lt_mul_of_pos_right hmain (mul_pos hk_pos hs6_pos)
  nlinarith

/-- Counterexample 4b (`main.tex:175-186`, `q = 1`):
At `q = 1`, on `balancedTree H` (`k = 2^H`), achieving total variance `≤ 1` forces `M ≥ k H`
and total `U`-applications `≥ (k - 1) k H s_min⁻⁶`, which exceeds `B k² s_min⁻⁶` for sufficiently
large `H`. -/
theorem author_q_eq_one_runtime_superquadratic {smin B : ℝ} (hs : 0 < smin) (hB : 0 < B) :
    ∃ H : ℕ, 1 ≤ H ∧
      ∀ M : ℝ, 0 < M →
        (∑ v ∈ (balancedTree H).ntNodes, ((balancedTree H).nodeVal v.1 v.2 : ℝ) / M ≤ 1) →
        B * ((balancedTree H).root : ℝ) ^ 2 * smin⁻¹ ^ 6 <
          ∑ v ∈ (balancedTree H).ntNodes,
            ((balancedTree H).nodeVal v.1 v.2 : ℝ) *
              (M * smin⁻¹ ^ 6 / ((balancedTree H).nodeVal v.1 v.2 : ℝ)) := by
  let H : ℕ := Nat.ceil (2 * B) + 2
  refine ⟨H, by omega, fun M hM hvar ↦ ?_⟩
  have hsum_val :
      ∑ v ∈ (balancedTree H).ntNodes, ((balancedTree H).nodeVal v.1 v.2 : ℝ) =
        (H : ℝ) * ((2 ^ H : ℕ) : ℝ) := by
    rw [balancedTree_sum_ntNodes H (fun m ↦ (m : ℝ))]
    have hterm (h : ℕ) (hh : h ∈ Finset.range H) :
        (2 ^ h : ℝ) * ((2 ^ (H - h) : ℕ) : ℝ) = ((2 ^ H : ℕ) : ℝ) := by
      have hh_lt : h < H := Finset.mem_range.mp hh
      push_cast
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hh_lt)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hM_lb : (H : ℝ) * ((2 ^ H : ℕ) : ℝ) ≤ M := by
    rw [← Finset.sum_div, hsum_val, div_le_one hM] at hvar
    exact hvar
  have hcost_eq :
      ∑ v ∈ (balancedTree H).ntNodes,
          ((balancedTree H).nodeVal v.1 v.2 : ℝ) *
            (M * smin⁻¹ ^ 6 / ((balancedTree H).nodeVal v.1 v.2 : ℝ)) =
        (((2 ^ H - 1 : ℕ) : ℝ)) * (M * smin⁻¹ ^ 6) := by
    have hterm (v : ℕ × ℕ) (hv : v ∈ (balancedTree H).ntNodes) :
        ((balancedTree H).nodeVal v.1 v.2 : ℝ) *
            (M * smin⁻¹ ^ 6 / ((balancedTree H).nodeVal v.1 v.2 : ℝ)) =
          M * smin⁻¹ ^ 6 := by
      have hge2 : 2 ≤ (balancedTree H).nodeVal v.1 v.2 :=
        ((BinarySumTree.mem_ntNodes_iff _ _).mp hv).2.2
      have hne : ((balancedTree H).nodeVal v.1 v.2 : ℝ) ≠ 0 := by
        exact_mod_cast (by omega : (balancedTree H).nodeVal v.1 v.2 ≠ 0)
      exact mul_div_cancel₀ _ hne
    rw [Finset.sum_congr rfl hterm, Finset.sum_const,
      (balancedTree H).card_ntNodes_eq (Nat.one_le_two_pow), nsmul_eq_mul]
    rfl
  rw [hcost_eq]
  have hk_ge2 : (2 : ℝ) ≤ ((2 ^ H : ℕ) : ℝ) := by
    have h1 : 1 ≤ H := by omega
    exact_mod_cast (calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ H := Nat.pow_le_pow_right (by norm_num) h1)
  have hkm1 : ((2 ^ H : ℕ) : ℝ) / 2 ≤ ((2 ^ H - 1 : ℕ) : ℝ) := by
    have h1 : 1 ≤ 2 ^ H := Nat.one_le_two_pow
    rw [Nat.cast_sub h1, Nat.cast_one]
    linarith
  have hH_gt : 2 * B < (H : ℝ) := by
    have hceil : 2 * B ≤ (Nat.ceil (2 * B) : ℝ) := Nat.le_ceil _
    have hcast : (H : ℝ) = (Nat.ceil (2 * B) : ℝ) + 2 := by simp [H]
    linarith
  have hs6_pos : 0 < smin⁻¹ ^ 6 := by positivity
  have hk_pos : (0 : ℝ) < ((2 ^ H : ℕ) : ℝ) := by positivity
  change B * ((2 ^ H : ℕ) : ℝ) ^ 2 * smin⁻¹ ^ 6 < _
  have h1 : ((2 ^ H : ℕ) : ℝ) / 2 * ((H : ℝ) * ((2 ^ H : ℕ) : ℝ)) ≤
      ((2 ^ H - 1 : ℕ) : ℝ) * M :=
    mul_le_mul hkm1 hM_lb (by positivity) (by positivity)
  have h2 : B * ((2 ^ H : ℕ) : ℝ) ^ 2 < ((2 ^ H : ℕ) : ℝ) / 2 * ((H : ℝ) * ((2 ^ H : ℕ) : ℝ)) := by
    have hsq : 0 < ((2 ^ H : ℕ) : ℝ) ^ 2 := sq_pos_of_pos hk_pos
    have hhalf : B < (H : ℝ) / 2 := by linarith
    have hmul := mul_lt_mul_of_pos_right hhalf hsq
    linarith
  nlinarith

/-- Counterexample 5 (`main.tex:198`, truncated-leaf `k'` runtime speedup):
On the balanced binary sum tree of root `k = 2^H · k'` (`k' = 2^m`, `H ≥ 1`), by Cauchy-Schwarz
ANY positive variance allocation `σ²` across `ntNodesAbove k'` with total variance `≤ ε²` incurs
at least `(1 / 2) · (k² / k') ε⁻² s_min⁻⁶` `U`-applications. Hence the claimed `Θ((k')²)`
reduction in total `U`-applications fails (for every `B > 0`, choosing `k' = 2^m > 2 B` beats
`B · (k² / (k')²) ε⁻² s_min⁻⁶`), while `BinarySumTree.truncated_runtime_and_measurements_le`
proves the sharp `Θ(k')` reduction in `U`-applications and `Θ((k')²)` reduction in measurement
count. -/
theorem truncated_leaf_quadratic_speedup_counterexample {ε smin B : ℝ}
    (hε : 0 < ε) (hs : 0 < smin) (hB : 0 < B) :
    ∃ (m H : ℕ), 1 ≤ H ∧
      let k' : ℕ := 2 ^ m
      let T : BinarySumTree := balancedTree (H + m)
      ∀ σSq : ℕ × ℕ → ℝ,
        (∀ v ∈ T.ntNodesAbove k', 0 < σSq v) →
        (∑ v ∈ T.ntNodesAbove k', σSq v ≤ ε ^ 2) →
        B * ((T.root : ℝ) ^ 2 / ((k' : ℝ) ^ 2 * ε ^ 2 * smin ^ 6)) <
          ∑ v ∈ T.ntNodesAbove k',
            ((T.nodeVal v.1 v.2 : ℝ) / (σSq v * smin ^ 6)) := by
  let m : ℕ := Nat.ceil (2 * B) + 1
  refine ⟨m, 1, le_refl 1, ?_⟩
  dsimp only
  intro σSq hσ_pos hσ_sum
  set k' : ℕ := 2 ^ m
  set T : BinarySumTree := balancedTree (1 + m)
  have hroot_mem : (0, 0) ∈ T.ntNodesAbove k' := by
    rw [BinarySumTree.mem_ntNodesAbove_iff, balancedTree_hMax]
    refine ⟨by omega, by norm_num, ?_⟩
    have hv : T.nodeVal 0 0 = 2 ^ (1 + m) := by simp [T, balancedTree]
    rw [hv, pow_add, pow_one]
    have hk'_pos : 0 < 2 ^ m := pow_pos (by norm_num) m
    omega
  have hcs :
      (T.nodeVal 0 0 : ℝ) ≤
        (∑ v ∈ T.ntNodesAbove k', σSq v) *
          (∑ v ∈ T.ntNodesAbove k', (T.nodeVal v.1 v.2 : ℝ) / σSq v) := by
    have h1 : σSq (0, 0) ≤ ∑ v ∈ T.ntNodesAbove k', σSq v :=
      Finset.single_le_sum (fun v hv ↦ le_of_lt (hσ_pos v hv)) hroot_mem
    have h2 : (T.nodeVal 0 0 : ℝ) / σSq (0, 0) ≤
        ∑ v ∈ T.ntNodesAbove k', (T.nodeVal v.1 v.2 : ℝ) / σSq v :=
      Finset.single_le_sum (f := fun v ↦ (T.nodeVal v.1 v.2 : ℝ) / σSq v)
        (fun v hv ↦ div_nonneg (Nat.cast_nonneg _) (le_of_lt (hσ_pos v hv))) hroot_mem
    have hpos0 : 0 < σSq (0, 0) := hσ_pos (0, 0) hroot_mem
    calc
      (T.nodeVal 0 0 : ℝ) = σSq (0, 0) * ((T.nodeVal 0 0 : ℝ) / σSq (0, 0)) :=
        (mul_div_cancel₀ _ (ne_of_gt hpos0)).symm
      _ ≤ (∑ v ∈ T.ntNodesAbove k', σSq v) *
            (∑ v ∈ T.ntNodesAbove k', (T.nodeVal v.1 v.2 : ℝ) / σSq v) :=
        mul_le_mul h1 h2 (div_nonneg (Nat.cast_nonneg _) (le_of_lt hpos0))
          (Finset.sum_nonneg fun v hv ↦ le_of_lt (hσ_pos v hv))
  have hroot_eq : (T.root : ℝ) = 2 * (k' : ℝ) := by
    simp only [T, balancedTree, k', pow_add, pow_one, Nat.cast_mul, Nat.cast_ofNat]
  have hnode0 : (T.nodeVal 0 0 : ℝ) = 2 * (k' : ℝ) := by
    simpa [T, BinarySumTree.nodeVal_zero_zero] using hroot_eq
  have hk'_pos : (0 : ℝ) < (k' : ℝ) := by positivity
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hs6_pos : 0 < smin ^ 6 := pow_pos hs 6
  have hlb : 2 * (k' : ℝ) / (ε ^ 2 * smin ^ 6) ≤
      ∑ v ∈ T.ntNodesAbove k', ((T.nodeVal v.1 v.2 : ℝ) / (σSq v * smin ^ 6)) := by
    have h1 : 2 * (k' : ℝ) / ε ^ 2 ≤
        ∑ v ∈ T.ntNodesAbove k', (T.nodeVal v.1 v.2 : ℝ) / σSq v := by
      rw [div_le_iff₀ hε2_pos]
      rw [hnode0] at hcs
      have hsum_nn : 0 ≤ ∑ v ∈ T.ntNodesAbove k', (T.nodeVal v.1 v.2 : ℝ) / σSq v :=
        Finset.sum_nonneg fun v hv ↦ div_nonneg (Nat.cast_nonneg _) (le_of_lt (hσ_pos v hv))
      nlinarith
    have hdiv :
        ∑ v ∈ T.ntNodesAbove k', ((T.nodeVal v.1 v.2 : ℝ) / (σSq v * smin ^ 6)) =
          (∑ v ∈ T.ntNodesAbove k', (T.nodeVal v.1 v.2 : ℝ) / σSq v) / smin ^ 6 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ ↦ by rw [div_div]
    rw [hdiv, ← div_div]
    exact div_le_div_of_nonneg_right h1 (le_of_lt hs6_pos)
  have hk'_gt : 2 * B < (k' : ℝ) := by
    have hm_le : (m : ℝ) ≤ (2 ^ m : ℕ) := by
      exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := m))
    have hceil : 2 * B ≤ (Nat.ceil (2 * B) : ℝ) := Nat.le_ceil _
    have hm_eq : (m : ℝ) = (Nat.ceil (2 * B) : ℝ) + 1 := by simp [m]
    linarith
  have hlhs_eq :
      B * ((T.root : ℝ) ^ 2 / ((k' : ℝ) ^ 2 * ε ^ 2 * smin ^ 6)) =
        4 * B / (ε ^ 2 * smin ^ 6) := by
    rw [hroot_eq]
    field_simp [ne_of_gt hk'_pos, ne_of_gt hε2_pos, ne_of_gt hs6_pos]
    ring
  rw [hlhs_eq]
  have hstrict : 4 * B / (ε ^ 2 * smin ^ 6) < 2 * (k' : ℝ) / (ε ^ 2 * smin ^ 6) :=
    div_lt_div_of_pos_right (by linarith) (mul_pos hε2_pos hs6_pos)
  linarith

/-! ### Part 2: Non-Degenerate Intended-Domain Joint-Hypothesis Witnesses -/

/-- Concrete 2-qubit Hadamard state-preparation gate layer `W = H ⊗ H` (`Qubits 2`). -/
noncomputable def witnessWLayer : Layer 2 where
  gates :=
    [⟨1, Gate.hadamard, ⟨fun _ ↦ 0, fun i j _ ↦ Subsingleton.elim i j⟩⟩,
     ⟨1, Gate.hadamard, ⟨fun _ ↦ 1, fun i j _ ↦ Subsingleton.elim i j⟩⟩]
  disjoint := by
    rw [List.pairwise_cons]
    refine ⟨?_, List.pairwise_singleton _ _⟩
    intro g hg
    simp only [List.mem_singleton] at hg
    subst hg
    rw [Set.disjoint_left]
    rintro x ⟨_, rfl⟩ ⟨_, h⟩
    change (1 : Fin 2) = (0 : Fin 2) at h
    exact absurd h (by decide)

/-- Concrete 2-qubit state-preparation unitary `W = H ⊗ H` preparing `|++⟩`. -/
noncomputable def witnessW : Matrix.unitaryGroup (Fin 2 → Bool) ℂ :=
  witnessWLayer.matrix

/-- Concrete 2-qubit diagonal phase unitary `U = diag(1, 1, 1, i)` (controlled-`S` gate, order 4,
non-identity, 1D nearest-neighbor local). -/
noncomputable def witnessUGate : Gate 2 :=
  ⟨Matrix.diagonal (fun x ↦ if x 0 && x 1 then Complex.I else 1), by
    rw [Matrix.mem_unitaryGroup_iff']
    ext y x
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single x]
    · by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte]
        by_cases h : (y 0 && y 1) = true <;> simp [h]
      · simp [hyx, Ne.symm hyx]
    · intro b _ hbx; simp [hbx]
    · intro hx; exact absurd (Finset.mem_univ x) hx⟩

/-- Concrete depth-1 local layer for `witnessUGate`. -/
noncomputable def witnessULayer : Layer 2 :=
  Layer.singleton ⟨2, witnessUGate, Function.Embedding.refl (Fin 2)⟩

/-- Concrete 2-qubit initial state `|ψ⟩ = W |00⟩ = |++⟩`. -/
noncomputable def witnessPsi : Qubits 2 :=
  unitaryEquiv witnessW (zeroState 2)

/-- Concrete non-power-of-2 unbalanced binary sum tree (`k = 5`, `x_min = 1 / 3`, `x = 2 / 5`). -/
noncomputable def witnessTree : BinarySumTree where
  root := 5
  xmin := 1 / 3
  hxmin_pos := by norm_num
  hxmin_le := by norm_num
  splitX := fun _ _ ↦ 2 / 5
  hx_lo := fun _ _ ↦ by norm_num
  hx_hi := fun _ _ ↦ by norm_num

private theorem witnessPsi_apply (x : Fin 2 → Bool) :
    witnessPsi.ofLp x = (1 / 2 : ℂ) := by
  have hsqrt : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    norm_cast
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  let g0 : PlacedGate 2 := ⟨1, Gate.hadamard, ⟨fun _ ↦ 0, fun i j _ ↦ Subsingleton.elim i j⟩⟩
  let g1 : PlacedGate 2 := ⟨1, Gate.hadamard, ⟨fun _ ↦ 1, fun i j _ ↦ Subsingleton.elim i j⟩⟩
  have h0 (y : Fin 2 → Bool) :
      (unitaryEquiv g0.matrix (zeroState 2)).ofLp y =
        if y 1 = false then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by
    simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, zeroState_ofLp]
    rw [Finset.sum_eq_single (zeroBitString 2)]
    · simp only [↓reduceIte, mul_one, g0, PlacedGate.matrix_apply]
      by_cases hy1 : y 1 = false
      · have hoff : ∀ j : Fin 2, (¬∃ i : Fin 1, (⟨fun _ ↦ 0,
            fun a b _ ↦ Subsingleton.elim a b⟩ : Fin 1 ↪ Fin 2) i = j) →
            y j = zeroBitString 2 j := by
          intro j hj
          fin_cases j
          · exfalso; exact hj ⟨0, rfl⟩
          · simpa [zeroBitString_apply] using hy1
        rw [ite_eq_left_of_eq_true _ _ (eq_true hoff), ite_eq_left_of_eq_true _ _ (eq_true hy1),
          Gate.hadamard_apply]
        simp [zeroBitString_apply]
      · have hnot : ¬∀ j : Fin 2, (¬∃ i : Fin 1, (⟨fun _ ↦ 0,
            fun a b _ ↦ Subsingleton.elim a b⟩ : Fin 1 ↪ Fin 2) i = j) →
            y j = zeroBitString 2 j := by
          intro h
          exact hy1 (by
            simpa [zeroBitString_apply] using h 1 (by
              rintro ⟨_, h01⟩
              change (0 : Fin 2) = (1 : Fin 2) at h01
              exact absurd h01 (by decide)))
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot),
          ite_eq_right_of_eq_false _ _ (eq_false hy1)]
    · intro z _ hz; simp [hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hW_eq : witnessPsi = unitaryEquiv g1.matrix (unitaryEquiv g0.matrix (zeroState 2)) := by
    rw [witnessPsi, witnessW, Layer.matrix_eq]
    simp [witnessWLayer, Circuit.matrix_cons, Circuit.matrix_nil, unitaryEquiv_mul, g0, g1]
  rw [hW_eq, unitaryEquiv_apply]
  simp only [Matrix.mulVec, dotProduct]
  let z0 : Fin 2 → Bool := fun i ↦ if i = 0 then x 0 else false
  rw [Finset.sum_eq_single z0]
  · rw [h0 z0]
    have hz1 : z0 1 = false := rfl
    simp only [hz1, ↓reduceIte, g1, PlacedGate.matrix_apply]
    have hoff : ∀ j : Fin 2, (¬∃ i : Fin 1, (⟨fun _ ↦ 1,
        fun a b _ ↦ Subsingleton.elim a b⟩ : Fin 1 ↪ Fin 2) i = j) → x j = z0 j := by
      intro j hj
      fin_cases j
      · simp [z0]
      · exfalso; exact hj ⟨0, rfl⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hoff), Gate.hadamard_apply]
    change (if (x 1 && z0 1) = true then -1 else 1) *
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2
    simp only [hz1, Bool.and_false, Bool.false_eq_true, ↓reduceIte, one_mul]
    exact hsqrt
  · intro z _ hz
    by_cases hz1 : z 1 = false
    · have h0ne : x 0 ≠ z 0 := by
        intro h0eq
        apply hz
        ext j
        fin_cases j
        · exact h0eq.symm
        · exact hz1
      have hnot : ¬∀ j : Fin 2, (¬∃ i : Fin 1, (⟨fun _ ↦ 1,
          fun a b _ ↦ Subsingleton.elim a b⟩ : Fin 1 ↪ Fin 2) i = j) → x j = z j := by
        intro h
        exact h0ne (h 0 (by
          rintro ⟨_, h10⟩
          change (1 : Fin 2) = (0 : Fin 2) at h10
          exact absurd h10 (by decide)))
      simp only [g1, PlacedGate.matrix_apply]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), zero_mul]
    · rw [h0 z, ite_eq_right_of_eq_false _ _ (eq_false hz1), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Concrete unitary equivalence `U = diag(1, 1, 1, i)` on `Qubits 2`. -/
noncomputable def witnessU : Qubits 2 ≃ₗᵢ[ℂ] Qubits 2 :=
  unitaryEquiv witnessUGate

private theorem witnessU_pow_apply (k : ℕ) (ψ : Qubits 2) (x : Fin 2 → Bool) :
    ((witnessU ^ k) ψ).ofLp x = (if x 0 && x 1 then Complex.I ^ k else 1) * ψ.ofLp x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep :
        ((witnessU ^ (k + 1)) ψ).ofLp x =
          (unitaryEquiv witnessUGate ((witnessU ^ k) ψ)).ofLp x := by
      rw [pow_succ']; rfl
    rw [hstep, unitaryEquiv_apply]
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single x]
    · rw [ih]
      simp only [witnessUGate, Matrix.diagonal_apply, ↓reduceIte]
      by_cases h : (x 0 && x 1) = true <;> simp [h, pow_succ', mul_assoc]
    · intro y _ hy
      simp [witnessUGate, Ne.symm hy]
    · intro h; exact absurd (Finset.mem_univ _) h

private theorem overlapMod_eq_norm_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (U : H ≃ₗᵢ[ℂ] H) (ψ : H) (k : ℕ) :
    overlapMod U ψ k = ‖⟪ψ, (U ^ k) ψ⟫_ℂ‖ := by
  rw [← overlapMod_mul_exp_arg U ψ k, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (overlapMod_nonneg U ψ k), mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Exact overlap formula for the 2-qubit witness system:
`⟨ψ | U^k | ψ⟩ = (3 + i^k) / 4` for every `k : ℕ`. -/
theorem witness_inner_pow (k : ℕ) :
    ⟪witnessPsi, (witnessU ^ k) witnessPsi⟫_ℂ = (3 + Complex.I ^ k) / 4 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hsum :
      ∑ x : Fin 2 → Bool,
          ((witnessU ^ k) witnessPsi).ofLp x * star (witnessPsi.ofLp x) =
        ∑ x : Fin 2 → Bool, (if x 0 && x 1 then Complex.I ^ k else 1) / 4 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [witnessU_pow_apply, witnessPsi_apply]
    have hstar : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
    rw [hstar]
    ring
  change ∑ x : Fin 2 → Bool, ((witnessU ^ k) witnessPsi).ofLp x * star (witnessPsi.ofLp x) = _
  rw [hsum]
  let b00 : Fin 2 → Bool := fun _ ↦ false
  let b01 : Fin 2 → Bool := fun i ↦ if i = 0 then false else true
  let b10 : Fin 2 → Bool := fun i ↦ if i = 0 then true else false
  let b11 : Fin 2 → Bool := fun _ ↦ true
  have huniv : (Finset.univ : Finset (Fin 2 → Bool)) = {b00, b01, b10, b11} := by
    ext f
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h0 : f 0 = true <;> by_cases h1 : f 1 = true
    · right; right; right; ext i; fin_cases i <;> simp [b11, h0, h1]
    · right; right; left; ext i; fin_cases i <;> simp [b10, h0, h1]
    · right; left; ext i; fin_cases i <;> simp [b01, h0, h1]
    · left; ext i; fin_cases i <;> simp [b00, h0, h1]
  have hne1 : b00 ∉ ({b01, b10, b11} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
    exact ⟨fun h ↦ by have := congrFun h 1; simp [b00, b01] at this,
      fun h ↦ by have := congrFun h 0; simp [b00, b10] at this,
      fun h ↦ by have := congrFun h 0; simp [b00, b11] at this⟩
  have hne2 : b01 ∉ ({b10, b11} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
    exact ⟨fun h ↦ by have := congrFun h 0; simp [b01, b10] at this,
      fun h ↦ by have := congrFun h 0; simp [b01, b11] at this⟩
  have hne3 : b10 ∉ ({b11} : Finset _) := by
    simp only [Finset.mem_singleton]
    exact fun h ↦ by have := congrFun h 1; simp [b10, b11] at this
  rw [huniv, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_insert hne3,
    Finset.sum_singleton]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [b00, b01, b10, b11, h10, Bool.false_and, Bool.and_false, Bool.true_and,
    ↓reduceIte, Bool.false_eq_true]
  ring

/-- Every overlap modulus in the 2-qubit witness system is bounded below by `1 / 2`:
`1 / 2 ≤ |⟨ψ | U^k | ψ⟩|` for all `k : ℕ`. -/
theorem witness_overlapMod_ge_half (k : ℕ) :
    (1 / 2 : ℝ) ≤ overlapMod witnessU witnessPsi k := by
  rw [overlapMod_eq_norm_inner, witness_inner_pow, norm_div, Complex.norm_ofNat]
  have htri := norm_sub_norm_le (3 : ℂ) (-(Complex.I ^ k))
  rw [sub_neg_eq_add, norm_neg, norm_pow, Complex.norm_I, one_pow, Complex.norm_ofNat] at htri
  linarith

/-- Joint non-vacuity and non-degeneracy witness for the Sandwich test, binary sum tree, and
1D-local layered circuit theorems:
on the 2-qubit system `(Qubits 2, W = H ⊗ H, U = diag(1, 1, 1, i), |ψ⟩ = |++⟩)` and the
non-power-of-2 unbalanced tree `witnessTree` (`k = 5, x_min = 1/3, x = 2/5`):
1. `U ≠ 1` and `|ψ⟩` is not an eigenstate (`0 < r_1 < 1`, `r_2 = 1 / 2`, `θ_1 ≠ 0`);
2. all hypotheses of `sin_sandwichOmega_eq` and `exp_I_phase_diff_unique_of_two_angles` hold
   simultaneously at `a = 2, b = 3, φ₁ = π / 4, φ₂ = 3 π / 4`;
3. `1 / 2 ≤ r_k ≤ 1` for every `k : ℕ` (so `s_min = 1 / 2 > 0` uniformly across the tree);
4. `[witnessULayer]` is a depth-1, 1D nearest-neighbor local (`IsLocal 1`) circuit whose
   SWAP-routed controlled circuit implements `c-U` with radius `≤ 2` and depth `≤ 6`. -/
theorem sandwichTest_nondegenerate_joint_witness :
    ‖witnessPsi‖ = 1 ∧
      witnessU ≠ 1 ∧
      (1 / 2 : ℝ) ≤ overlapMod witnessU witnessPsi 1 ∧
      overlapMod witnessU witnessPsi 1 < 1 ∧
      overlapMod witnessU witnessPsi 2 = 1 / 2 ∧
      overlapArg witnessU witnessPsi 1 ≠ 0 ∧
      (∀ k : ℕ, (1 / 2 : ℝ) ≤ overlapMod witnessU witnessPsi k ∧
        overlapMod witnessU witnessPsi k ≤ 1) ∧
      Real.sin (Real.pi / 4) ≠ 0 ∧
      Real.sin (3 * Real.pi / 4 - Real.pi / 4) ≠ 0 ∧
      LayeredCircuitIsLocal 1 ([witnessULayer] : LayeredCircuit 2) ∧
      LayeredCircuit.matrix (localControlledCircuit [witnessULayer]) =
        controlledUnitary (LayeredCircuit.matrix [witnessULayer]) ∧
      LayeredCircuit.depth (localControlledCircuit [witnessULayer]) ≤ 6 ∧
      witnessTree.root = 5 ∧
      witnessTree.ntNodes.card = 4 ∧
      2 ≤ witnessTree.hMax := by
  have hpsi : ‖witnessPsi‖ = 1 := by
    rw [witnessPsi, LinearIsometryEquiv.norm_map, norm_zeroState]
  have h1_inner : ⟪witnessPsi, (witnessU ^ 1) witnessPsi⟫_ℂ = (3 + Complex.I) / 4 := by
    simpa using witness_inner_pow 1
  have h2_inner : ⟪witnessPsi, (witnessU ^ 2) witnessPsi⟫_ℂ = 1 / 2 := by
    rw [witness_inner_pow, Complex.I_sq]; ring
  have hr1_lt : overlapMod witnessU witnessPsi 1 < 1 := by
    rw [overlapMod_eq_norm_inner, h1_inner, norm_div, Complex.norm_ofNat]
    have hsq : ‖(3 : ℂ) + Complex.I‖ ^ 2 = 10 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      norm_num
    have hlt : ‖(3 : ℂ) + Complex.I‖ < 4 := by
      nlinarith [norm_nonneg ((3 : ℂ) + Complex.I)]
    linarith
  have hr2_eq : overlapMod witnessU witnessPsi 2 = 1 / 2 := by
    rw [overlapMod_eq_norm_inner, h2_inner]
    norm_num
  have hU_ne : witnessU ≠ 1 := by
    intro h1
    have h0 : overlapMod witnessU witnessPsi 2 = 1 := by
      rw [overlapMod_eq_norm_inner, h1, one_pow]
      change ‖⟪witnessPsi, witnessPsi⟫_ℂ‖ = 1
      rw [inner_self_eq_norm_sq_to_K, hpsi]
      simp
    linarith
  have harg1 : overlapArg witnessU witnessPsi 1 ≠ 0 := by
    intro h0
    have hpol := overlapMod_mul_exp_arg witnessU witnessPsi 1
    rw [h0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, h1_inner] at hpol
    have him := congrArg Complex.im hpol
    simp at him
  have hloc : LayeredCircuitIsLocal 1 ([witnessULayer] : LayeredCircuit 2) :=
    layeredCircuitIsLocal_singleton
      (layerIsLocal_singleton (placedGateIsLocal_of_le (by norm_num) _))
  have harity : ∀ L ∈ ([witnessULayer] : LayeredCircuit 2), ∀ g ∈ L.gates, 0 < g.arity := by
    intro L hL g hg
    simp only [List.mem_singleton] at hL; subst hL
    simp only [witnessULayer, Layer.singleton_gates, List.mem_singleton] at hg; subst hg
    norm_num
  have hsin1 : Real.sin (Real.pi / 4) ≠ 0 := by
    rw [Real.sin_pi_div_four]; positivity
  have hsin_diff : Real.sin (3 * Real.pi / 4 - Real.pi / 4) ≠ 0 := by
    have hsub : 3 * Real.pi / 4 - Real.pi / 4 = Real.pi / 2 := by ring
    rw [hsub, Real.sin_pi_div_two]
    norm_num
  have hdepth : LayeredCircuit.depth (localControlledCircuit [witnessULayer]) ≤ 6 := by
    have h := localControlledCircuit_depth_le [witnessULayer] harity
    have hlen : LayeredCircuit.depth ([witnessULayer] : LayeredCircuit 2) = 1 := by
      rw [LayeredCircuit.depth_eq_length]; rfl
    rw [hlen] at h
    omega
  have htree_card : witnessTree.ntNodes.card = 4 := by
    have h := witnessTree.card_ntNodes_eq (by simp [witnessTree])
    simpa [witnessTree] using h
  have htree_hMax : 2 ≤ witnessTree.hMax := by
    have h1 := witnessTree.hMax_ge_log_div_log_two (by simp [witnessTree])
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog5 : Real.log 2 < Real.log 5 := Real.log_lt_log (by norm_num) (by norm_num)
    have hgt1 : (1 : ℝ) < Real.log 5 / Real.log 2 := (one_lt_div hlog2).mpr hlog5
    have hcast : (1 : ℝ) < (witnessTree.hMax : ℝ) := by
      have hroot : (witnessTree.root : ℝ) = 5 := by simp [witnessTree]
      rw [hroot] at h1
      linarith
    have hnat : 1 < witnessTree.hMax := by exact_mod_cast hcast
    omega
  refine ⟨hpsi, hU_ne, witness_overlapMod_ge_half 1, hr1_lt, hr2_eq, harg1,
    fun k ↦ ⟨witness_overlapMod_ge_half k, overlapMod_le_one witnessU hpsi k⟩,
    hsin1, hsin_diff, hloc, localControlledCircuit_matrix [witnessULayer] harity, hdepth,
    rfl, htree_card, htree_hMax⟩

end Papers.arxiv_2507_23716

end
