module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami, Xin Lyu, Weiqiang
   Yuan, "Cell-Probe Lower Bounds via Semi-Random CSP Refutation: Simplified and the
   Odd-Locality Case", arXiv:2507.22265, https://arxiv.org/abs/2507.22265. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22265.BitProbe
public import Papers.arxiv_2507_22265.WeakRefutation
public import Papers.arxiv_2507_22265.XORReduction

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive Bit-Probe Helpers (Section 5.2: Normalization, Constants, and Lower-Arity Refutation)

Supporting machinery for **Theorems 11 and 3** (`Papers.«arxiv-2507.22265».AdaptiveBitProbe`):
- **Canonical depth-`t` Boolean decision-tree normalization** (`mapDTCoord`, `canonTree`,
  `depth_canonTree_le`, `exists_canonTree_repr`): every depth-`≤ t` adaptive Boolean
  `WordDecisionTree n Bool Bool` factors through one of `2 ^ (2 ^ t)` canonical full depth-`t`
  trees (`main.tex:786-788`).
- **Adaptive exponents, constants, and bias-gap witnesses** (`adaptiveDenom`, `adaptiveStretchExp`,
  `cAdaptive`, `adaptiveBias`, `adaptive_bias_gap_at_L818`,
  `adaptive_bounded_moment_insufficient`): proves that invoking Theorem 9 at `main.tex:818`
  requires quasi-polynomial bias strictly smaller than `(cBias * n) ^ (-t)` for all `n ≥ 3`, and
  that no bounded moment `p ≥ 1` (independent of `n`, including `O(t ^ 2)`) suffices for the
  Kikuchi trace-method Markov bound at `main.tex:738-739`'s stretch.
- **Uniform lower-arity refutation helper** (`refute_adaptive_lower_scheme`): refutes any
  weighted `s`-XOR scheme (`s < t`) at `p = ⌈t * log n⌉₊` across all 4 arity regimes (`s = 0`,
  `s = 1`, even `s = 2q`, odd `s ≥ 3`) for all `n ≥ 32 * t`.
-/

public section

namespace Papers.arxiv_2507_22265

open Finset Cslib Cslib.BitString Cslib.Probability.PMF
open scoped BigOperators

/-! ### Canonical Depth-`t` Boolean Decision-Tree Normalization (`main.tex:786-788`) -/

/-- Relabel queried coordinates of a `Cslib.DecisionTree` along a map `f : α → β`. -/
def mapDTCoord {α β γ : Type*} (f : α → β) : DecisionTree α γ → DecisionTree β γ
  | .leaf v => .leaf v
  | .node a t₀ t₁ => .node (f a) (mapDTCoord f t₀) (mapDTCoord f t₁)

/-- `mapDTCoord` commutes with `DecisionTree.eval`. -/
@[simp]
theorem eval_mapDTCoord {α β γ : Type*} (f : α → β) (T : DecisionTree α γ) (z : β → Bool) :
    (mapDTCoord f T).eval z = T.eval (fun a ↦ z (f a)) := by
  induction T with
  | leaf v => rfl
  | node a t₀ t₁ ih₀ ih₁ =>
    cases h : z (f a) <;> simp [mapDTCoord, h, ih₀, ih₁]

/-- `mapDTCoord` preserves `DecisionTree.depth`. -/
@[simp]
theorem depth_mapDTCoord {α β γ : Type*} (f : α → β) (T : DecisionTree α γ) :
    (mapDTCoord f T).depth = T.depth := by
  induction T with
  | leaf v => rfl
  | node a t₀ t₁ ih₀ ih₁ => simp [mapDTCoord, ih₀, ih₁]

/-- Left-subtree coordinate embedding `Fin (2 ^ t - 1) → Fin (2 ^ (t + 1) - 1)`. -/
private def canonIdxLeft (t : ℕ) (j : Fin (2 ^ t - 1)) : Fin (2 ^ (t + 1) - 1) :=
  ⟨j.val + 1, by
    have hj := j.isLt
    have h1 : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by norm_num)
    rw [pow_succ]
    omega⟩

/-- Right-subtree coordinate embedding `Fin (2 ^ t - 1) → Fin (2 ^ (t + 1) - 1)`. -/
private def canonIdxRight (t : ℕ) (j : Fin (2 ^ t - 1)) : Fin (2 ^ (t + 1) - 1) :=
  ⟨j.val + 2 ^ t, by
    have hj := j.isLt
    have h1 : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by norm_num)
    rw [pow_succ]
    omega⟩

/-- Canonical full depth-`t` Boolean decision tree on `2 ^ t - 1` variables determined solely by
its `2 ^ t` leaf outputs `leaf : (Fin t → Bool) → Bool`. -/
def canonTree : (t : ℕ) → ((Fin t → Bool) → Bool) → DecisionTree (Fin (2 ^ t - 1)) Bool
  | 0, leaf => .leaf (leaf Fin.elim0)
  | t + 1, leaf =>
    .node ⟨0, by
        have h1 : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by norm_num)
        rw [pow_succ]
        omega⟩
      (mapDTCoord (canonIdxLeft t) (canonTree t (fun s ↦ leaf (Fin.cons false s))))
      (mapDTCoord (canonIdxRight t) (canonTree t (fun s ↦ leaf (Fin.cons true s))))

/-- Every `canonTree t leaf` has depth at most `t`. -/
theorem depth_canonTree_le :
    ∀ (t : ℕ) (leaf : (Fin t → Bool) → Bool), (canonTree t leaf).depth ≤ t
  | 0, _ => by simp [canonTree]
  | t + 1, leaf => by
    simp only [canonTree, DecisionTree.depth_node, depth_mapDTCoord]
    exact Nat.succ_le_succ (max_le (depth_canonTree_le t _) (depth_canonTree_le t _))

/-- Evaluating `canonTree t` on a constant leaf function returns that constant. -/
private theorem eval_canonTree_const :
    ∀ (t : ℕ) (v : Bool) (z : Fin (2 ^ t - 1) → Bool),
      (canonTree t (fun _ ↦ v)).eval z = v
  | 0, _, _ => rfl
  | t + 1, v, z => by
    simp only [canonTree, DecisionTree.eval_node, eval_mapDTCoord]
    cases z ⟨0, _⟩ <;> exact eval_canonTree_const t v _

/-- Every depth-`≤ t` adaptive Boolean `WordDecisionTree n Bool Bool` (`0 < n`) factors through
`canonTree t leaf` for some leaf table `leaf : (Fin t → Bool) → Bool` and variable map
`vars : Fin (2 ^ t - 1) → Fin n`. -/
theorem exists_canonTree_repr {n : ℕ} (hn : 0 < n) :
    ∀ {t : ℕ} (T : WordDecisionTree n Bool Bool), T.HasDepthLe t →
      ∃ (leaf : (Fin t → Bool) → Bool) (vars : Fin (2 ^ t - 1) → Fin n),
        ∀ x : Fin n → Bool, T.eval x = (canonTree t leaf).eval (fun j ↦ x (vars j))
  | 0, .leaf v, _ => ⟨fun _ ↦ v, fun j ↦ Fin.elim0 j, fun _ ↦ by simp [canonTree]⟩
  | 0, .node j br, h => False.elim (WordDecisionTree.hasDepthLe_node_zero j br h)
  | t + 1, .leaf v, _ =>
    ⟨fun _ ↦ v, fun _ ↦ ⟨0, hn⟩, fun x ↦ by
      rw [WordDecisionTree.eval_leaf, eval_canonTree_const]⟩
  | t + 1, .node i br, h => by
    have h0 : (br false).HasDepthLe t := (WordDecisionTree.hasDepthLe_node_succ t i br).mp h false
    have h1 : (br true).HasDepthLe t := (WordDecisionTree.hasDepthLe_node_succ t i br).mp h true
    obtain ⟨leaf0, vars0, heval0⟩ := exists_canonTree_repr hn (br false) h0
    obtain ⟨leaf1, vars1, heval1⟩ := exists_canonTree_repr hn (br true) h1
    let leaf (s : Fin (t + 1) → Bool) : Bool :=
      if s 0 then leaf1 (fun k ↦ s k.succ) else leaf0 (fun k ↦ s k.succ)
    let vars (u : Fin (2 ^ (t + 1) - 1)) : Fin n :=
      if h0 : u.val = 0 then i
      else if h1 : u.val < 2 ^ t then vars0 ⟨u.val - 1, by omega⟩
      else vars1 ⟨u.val - 2 ^ t, by
        have hu := u.isLt
        have hpow : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by norm_num)
        have h2pow : 2 ^ (t + 1) = 2 ^ t * 2 := pow_succ 2 t
        omega⟩
    have hvars0 : vars ⟨0, by
        have hpow : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by norm_num)
        rw [pow_succ]; omega⟩ = i := by
      simp [vars]
    have hvarsL : ∀ j : Fin (2 ^ t - 1), vars (canonIdxLeft t j) = vars0 j := by
      intro j
      have hj := j.isLt
      have hne : j.val + 1 ≠ 0 := by omega
      have hlt : j.val + 1 < 2 ^ t := by omega
      dsimp only [vars, canonIdxLeft]
      rw [dite_eq_right hne, dite_eq_left hlt]
      rfl
    have hvarsR : ∀ j : Fin (2 ^ t - 1), vars (canonIdxRight t j) = vars1 j := by
      intro j
      have hj := j.isLt
      have hpow : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by norm_num)
      have hne : j.val + 2 ^ t ≠ 0 := by omega
      have hnlt : ¬(j.val + 2 ^ t < 2 ^ t) := by omega
      dsimp only [vars, canonIdxRight]
      rw [dite_eq_right hne, dite_eq_right hnlt]
      congr 1; exact Fin.ext (by dsimp only; omega)
    have hleafF : (fun s : Fin t → Bool ↦ leaf (Fin.cons false s)) = leaf0 := by
      funext s; simp [leaf]
    have hleafT : (fun s : Fin t → Bool ↦ leaf (Fin.cons true s)) = leaf1 := by
      funext s; simp [leaf]
    refine ⟨leaf, vars, fun x ↦ ?_⟩
    rw [WordDecisionTree.eval_node]
    simp only [canonTree, DecisionTree.eval_node, eval_mapDTCoord, hvars0, hvarsL, hvarsR,
      hleafF, hleafT]
    cases hx : x i
    · simp only [Bool.cond_false]; exact heval0 x
    · simp only [Bool.cond_true]; exact heval1 x

/-! ### Constants, Exponents, and Bias-Gap Witness for Theorems 11 and 3 -/

/-- Denominator `t + 2` (odd `t`) or `t + 6` (even `t`) in the adaptive stretch exponent
(`main.tex:738-739`). -/
def adaptiveDenom (t : ℕ) : ℕ := if Even t then t + 6 else t + 2

/-- Explicit formula for `adaptiveDenom`. -/
theorem adaptiveDenom_eq (t : ℕ) : adaptiveDenom t = if Even t then t + 6 else t + 2 := by rfl

/-- Adaptive bit-probe stretch exponent `t / 2 - (t - 2) / (2 * adaptiveDenom t)`
(`main.tex:738-739`). -/
noncomputable def adaptiveStretchExp (t : ℕ) : ℝ :=
  (t : ℝ) / 2 - ((t : ℝ) - 2) / (2 * (adaptiveDenom t : ℝ))

/-- Explicit formula for `adaptiveStretchExp`. -/
theorem adaptiveStretchExp_eq (t : ℕ) :
    adaptiveStretchExp t = (t : ℝ) / 2 - ((t : ℝ) - 2) / (2 * (adaptiveDenom t : ℝ)) := by rfl

/-- Universal `t`-dependent stretch constant `c_adaptive(t)` (`main.tex:731`). -/
noncomputable def cAdaptive (t : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 ^ t + 1000 * t + 500) * cRefute ^ t

/-- Explicit formula for `cAdaptive`. -/
theorem cAdaptive_eq (t : ℕ) :
    cAdaptive t = (2 : ℝ) ^ (2 ^ t + 1000 * t + 500) * cRefute ^ t := by rfl

/-- Kikuchi level `r = max t ⌈n ^ (1 / adaptiveDenom t)⌉₊` for Theorem 11. -/
noncomputable def adaptiveLevelR (t n : ℕ) : ℕ :=
  max t ⌈(n : ℝ) ^ (1 / (adaptiveDenom t : ℝ))⌉₊

/-- Explicit formula for `adaptiveLevelR`. -/
theorem adaptiveLevelR_eq (t n : ℕ) :
    adaptiveLevelR t n = max t ⌈(n : ℝ) ^ (1 / (adaptiveDenom t : ℝ))⌉₊ := by rfl

/-- Quasi-polynomial bias threshold required when invoking Theorem 9 at `main.tex:818`
with `r = adaptiveLevelR t n`, `L = 4 * ⌈r * log n⌉₊`, and `ε' = 1 / (2 ^ (3 * t + 1) * 8 * L)`. -/
noncomputable def adaptiveBias (t n : ℕ) : ℝ :=
  let r := adaptiveLevelR t n
  let L := 4 * ⌈(r : ℝ) * Real.log n⌉₊
  let ε' := 1 / ((2 : ℝ) ^ (3 * t + 1) * (8 * (L : ℝ)))
  min ((cBias * (n : ℝ)) ^ (-(t : ℤ)))
    ((2 * (n : ℝ)) ^ (-(t : ℤ)) * (cAlmost * ε') ^ (4 * ⌈(t : ℝ) * Real.log n⌉₊))

/-- Explicit formula for `adaptiveBias`. -/
theorem adaptiveBias_eq (t n : ℕ) :
    adaptiveBias t n =
      let r := adaptiveLevelR t n
      let L := 4 * ⌈(r : ℝ) * Real.log n⌉₊
      let ε' := 1 / ((2 : ℝ) ^ (3 * t + 1) * (8 * (L : ℝ)))
      min ((cBias * (n : ℝ)) ^ (-(t : ℤ)))
        ((2 * (n : ℝ)) ^ (-(t : ℤ)) * (cAlmost * ε') ^ (4 * ⌈(t : ℝ) * Real.log n⌉₊)) := by
  rfl

/-- **Bias-Gap Witness at `main.tex:818`**:
For every `t ≥ 3` and `n ≥ 3`, Theorem 9's bias threshold at `main.tex:818` is strictly smaller
than `(cBias * n) ^ (-t)`. -/
theorem adaptive_bias_gap_at_L818 {t n : ℕ} (ht : 3 ≤ t) (hn : 3 ≤ n) :
    let r := adaptiveLevelR t n
    let L := 4 * ⌈(r : ℝ) * Real.log n⌉₊
    let ε' := 1 / ((2 : ℝ) ^ (3 * t + 1) * (8 * (L : ℝ)))
    (2 * (n : ℝ)) ^ (-(t : ℤ)) * (cAlmost * ε') ^ (4 * ⌈(t : ℝ) * Real.log n⌉₊) <
      (cBias * (n : ℝ)) ^ (-(t : ℤ)) := by
  intro r L ε'
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog3 : (1 : ℝ) < Real.log n := by
    have he : Real.exp 1 < 3 := by linarith only [Real.exp_one_lt_d9]
    have h1 : Real.log (Real.exp 1) < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) he
    rw [Real.log_exp] at h1
    exact h1.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hr_pos : 0 < r := lt_of_lt_of_le (by omega : 0 < t) (le_max_left _ _)
  have hL_pos : 0 < L := by
    have : 0 < ⌈(r : ℝ) * Real.log n⌉₊ :=
      Nat.ceil_pos.mpr (mul_pos (by exact_mod_cast hr_pos) (by linarith only [hlog3]))
    dsimp only [L]; omega
  have hε'_pos : 0 < ε' := by dsimp only [ε']; positivity
  have hε'_le1 : ε' ≤ 1 := by
    dsimp only [ε']
    have hden : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * t + 1) * (8 * (L : ℝ)) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * t + 1) := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
      nlinarith only [h1, h2]
    exact div_le_one_of_le₀ hden (by positivity)
  have hcA_lt : cAlmost < cBias⁻¹ := by
    rw [cAlmost_eq, cBias_eq, Real.exp_neg]
    apply inv_strictAnti₀ (by positivity)
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
    calc (2 : ℝ) ^ (100 : ℕ) < (2 : ℝ) ^ (2000 : ℕ) :=
          pow_lt_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ (Real.exp 1) ^ (2000 : ℕ) := pow_le_pow_left₀ (by norm_num) he1 2000
      _ = Real.exp ((2000 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 2000).symm
      _ = Real.exp 2000 := by norm_num
  have hbase_lt : cAlmost * ε' < cBias⁻¹ := by
    have hcA_pos : 0 < cAlmost := by rw [cAlmost_eq]; positivity
    calc cAlmost * ε' ≤ cAlmost * 1 := mul_le_mul_of_nonneg_left hε'_le1 hcA_pos.le
      _ = cAlmost := mul_one _
      _ < cBias⁻¹ := hcA_lt
  have hceil_ge : t ≤ 4 * ⌈(t : ℝ) * Real.log n⌉₊ := by
    have ht_lt : (t : ℝ) < (t : ℝ) * Real.log n := by
      have ht_pos : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
      nlinarith only [ht_pos, hlog3]
    have hle : t ≤ ⌈(t : ℝ) * Real.log n⌉₊ := by
      exact_mod_cast ht_lt.le.trans (Nat.le_ceil _)
    omega
  have h2n_le : (2 * (n : ℝ)) ^ (-(t : ℤ)) ≤ (n : ℝ) ^ (-(t : ℤ)) := by
    rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hn_pos.le (by linarith only [hn_pos]) t)
  have hrhs_eq : (cBias * (n : ℝ)) ^ (-(t : ℤ)) = (n : ℝ) ^ (-(t : ℤ)) * (cBias⁻¹) ^ t := by
    rw [_root_.zpow_neg, zpow_natCast, _root_.zpow_neg, zpow_natCast, mul_pow, mul_inv, inv_pow,
      mul_comm]
  rw [hrhs_eq]
  have hcA_pos : 0 < cAlmost * ε' := by rw [cAlmost_eq]; positivity
  have hcb_le1 : cBias⁻¹ ≤ 1 := by rw [cBias_eq]; exact inv_le_one_of_one_le₀ (by norm_num)
  have hpow_lt : (cAlmost * ε') ^ (4 * ⌈(t : ℝ) * Real.log n⌉₊) < (cBias⁻¹) ^ t := by
    calc (cAlmost * ε') ^ (4 * ⌈(t : ℝ) * Real.log n⌉₊)
        < (cBias⁻¹) ^ (4 * ⌈(t : ℝ) * Real.log n⌉₊) :=
          pow_lt_pow_left₀ hbase_lt hcA_pos.le (by omega)
      _ ≤ (cBias⁻¹) ^ t := pow_le_pow_of_le_one (by rw [cBias_eq]; positivity) hcb_le1 hceil_ge
  calc (2 * (n : ℝ)) ^ (-(t : ℤ)) * (cAlmost * ε') ^ (4 * ⌈(t : ℝ) * Real.log n⌉₊)
      ≤ (n : ℝ) ^ (-(t : ℤ)) * (cAlmost * ε') ^ (4 * ⌈(t : ℝ) * Real.log n⌉₊) :=
        mul_le_mul_of_nonneg_right h2n_le (by positivity)
    _ < (n : ℝ) ^ (-(t : ℤ)) * (cBias⁻¹) ^ t := mul_lt_mul_of_pos_left hpow_lt (by positivity)

/-- **Bounded-Moment Insufficiency Witness for Theorem 11**:
At the `main.tex:738-739` stretch (`t = 3`, `m' = cAdaptive 3 * n ^ (7 / 5) * (log n) ^ 5`), for
every fixed moment `p ≥ 1` (including any `p = O(t ^ 2)` independent of `n`), there exists
`n ≥ 32 * 3` such that the trace-method Markov upper bound
`n * (16 * p * n / (ε' ^ 2 * m')) ^ p` from `evenKikuchi_refute_at_min_level` (at `s = 2`,
`q = 1`) exceeds `1`. Because `r = n ^ (1 / adaptiveDenom t)` balances top-arity weak refutation
against lower-arity strong refutation with zero polynomial slack in `n`, a bounded-moment trace
bound cannot tighten `adaptiveBias t n` to polynomial `n ^ (-O(t))` at this stretch. -/
theorem adaptive_bounded_moment_insufficient (p : ℕ) (hp : 1 ≤ p) :
    ∃ n : ℕ, 32 * 3 ≤ n ∧
      let r := adaptiveLevelR 3 n
      let L := 4 * ⌈(r : ℝ) * Real.log n⌉₊
      let ε' := 1 / ((2 : ℝ) ^ (3 * 3 + 1) * (8 * (L : ℝ)))
      let m' : ℝ := cAdaptive 3 * (n : ℝ) ^ (adaptiveStretchExp 3) * (Real.log n) ^ 5
      1 < (n : ℝ) * (16 * (p : ℝ) * (n : ℝ) / (ε' ^ 2 * m')) ^ p := by
  have hcA_pos : 0 < cAdaptive 3 := by rw [cAdaptive_eq, cRefute_eq]; positivity
  let B : ℕ := ⌈cAdaptive 3 ^ p * (6 * (p : ℝ)) ^ (3 * p)⌉₊
  let A : ℕ := B + 10
  let n : ℕ := A ^ (6 * p)
  have h96 : 32 * 3 ≤ n := by
    have h1 : 32 * 3 ≤ 10 ^ 2 := by norm_num
    have h2 : 10 ^ 2 ≤ 10 ^ (6 * p) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 10 ^ (6 * p) ≤ A ^ (6 * p) := Nat.pow_le_pow_left (by omega : 10 ≤ A) (6 * p)
    dsimp only [n]
    omega
  refine ⟨n, h96, ?_⟩
  intro r L ε' m'
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn_eq : (n : ℝ) = (A : ℝ) ^ (6 * p) := by dsimp only [n]; rw [Nat.cast_pow]
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hd3 : adaptiveDenom 3 = 5 := by
    have hnot : ¬Even (3 : ℕ) := by decide
    rw [adaptiveDenom_eq, ite_eq_right hnot]
  have hexp3 : adaptiveStretchExp 3 = 7 / 5 := by
    rw [adaptiveStretchExp_eq, hd3]
    norm_num
  have hr_ge : (n : ℝ) ^ ((1 / 5 : ℝ)) ≤ (r : ℝ) := by
    dsimp only [r]
    rw [adaptiveLevelR_eq, hd3]
    have h1 : (n : ℝ) ^ ((1 / 5 : ℝ)) ≤ (⌈(n : ℝ) ^ (1 / ((5 : ℕ) : ℝ))⌉₊ : ℝ) := by
      rw [show (1 / ((5 : ℕ) : ℝ)) = (1 / 5 : ℝ) by norm_num]
      exact Nat.le_ceil _
    exact h1.trans (by exact_mod_cast le_max_right 3 _)
  have hL_ge : 4 * (n : ℝ) ^ ((1 / 5 : ℝ)) * Real.log (n : ℝ) ≤ (L : ℝ) := by
    dsimp only [L]
    push_cast
    have hceil : (r : ℝ) * Real.log (n : ℝ) ≤ (⌈(r : ℝ) * Real.log (n : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    nlinarith only [hr_ge, hceil, hlogn_pos]
  have hL_pos : (0 : ℝ) < (L : ℝ) := by
    have : (0 : ℝ) < 4 * (n : ℝ) ^ ((1 / 5 : ℝ)) * Real.log (n : ℝ) := by positivity
    linarith only [this, hL_ge]
  have hε'_pos : 0 < ε' := by dsimp only [ε']; positivity
  have hm'_pos : 0 < m' := by dsimp only [m']; positivity
  have hinv_ε'_ge : (n : ℝ) ^ ((1 / 5 : ℝ)) * Real.log (n : ℝ) ≤ 1 / ε' := by
    dsimp only [ε']
    rw [one_div_one_div]
    have hpos_rhs : (0 : ℝ) < (n : ℝ) ^ ((1 / 5 : ℝ)) * Real.log (n : ℝ) := by positivity
    have h1 : (2 : ℝ) ^ (3 * 3 + 1) * (8 * (4 * (n : ℝ) ^ ((1 / 5 : ℝ)) * Real.log (n : ℝ))) =
        32768 * ((n : ℝ) ^ ((1 / 5 : ℝ)) * Real.log (n : ℝ)) := by norm_num; ring
    have h2 : (2 : ℝ) ^ (3 * 3 + 1) * (8 * (4 * (n : ℝ) ^ ((1 / 5 : ℝ)) * Real.log (n : ℝ))) ≤
        (2 : ℝ) ^ (3 * 3 + 1) * (8 * (L : ℝ)) := by gcongr
    linarith only [hpos_rhs, h1, h2]
  have hinv_ε'_sq : (n : ℝ) ^ ((2 / 5 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (1 / ε') ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hinv_ε'_ge 2
    rw [mul_pow] at hsq
    have hrp : ((n : ℝ) ^ ((1 / 5 : ℝ))) ^ (2 : ℕ) = (n : ℝ) ^ ((2 / 5 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      norm_num
    rwa [hrp] at hsq
  have hn_mul : (n : ℝ) * (n : ℝ) ^ ((2 / 5 : ℝ)) = (n : ℝ) ^ ((7 / 5 : ℝ)) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]
    norm_num
  have hbase : 1 / (cAdaptive 3 * (Real.log (n : ℝ)) ^ 3) ≤
      16 * (p : ℝ) * (n : ℝ) / (ε' ^ 2 * m') := by
    have h1 : 1 / (cAdaptive 3 * (Real.log (n : ℝ)) ^ 3) =
        ((n : ℝ) ^ ((7 / 5 : ℝ)) * (Real.log (n : ℝ)) ^ 2) / m' := by
      dsimp only [m']
      rw [hexp3, div_eq_div_iff (by positivity) (by positivity)]
      ring
    have h2 : 16 * (p : ℝ) * (n : ℝ) / (ε' ^ 2 * m') =
        (16 * (p : ℝ) * ((n : ℝ) * (1 / ε') ^ 2)) / m' := by
      field_simp
    rw [h1, h2]
    apply div_le_div_of_nonneg_right _ hm'_pos.le
    have hp1 : (1 : ℝ) ≤ 16 * (p : ℝ) := by
      have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      linarith only [this]
    calc (n : ℝ) ^ ((7 / 5 : ℝ)) * (Real.log (n : ℝ)) ^ 2
        = 1 * ((n : ℝ) * ((n : ℝ) ^ ((2 / 5 : ℝ)) * (Real.log (n : ℝ)) ^ 2)) := by
            rw [one_mul, ← mul_assoc, hn_mul]
      _ ≤ (16 * (p : ℝ)) * ((n : ℝ) * (1 / ε') ^ 2) := by gcongr
  have hlogA : Real.log (A : ℝ) ≤ (A : ℝ) := by
    have h := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (A : ℝ) by exact_mod_cast (show 0 < A by omega))
    linarith only [h]
  have hlogn_le : Real.log (n : ℝ) ≤ (6 * (p : ℝ)) * (A : ℝ) := by
    rw [hn_eq, Real.log_pow]
    push_cast
    have h6p : (0 : ℝ) ≤ 6 * (p : ℝ) := by positivity
    nlinarith only [hlogA, h6p]
  have hlog_pow : (Real.log (n : ℝ)) ^ (3 * p) ≤ (6 * (p : ℝ)) ^ (3 * p) * (A : ℝ) ^ (3 * p) := by
    calc (Real.log (n : ℝ)) ^ (3 * p)
        ≤ ((6 * (p : ℝ)) * (A : ℝ)) ^ (3 * p) := pow_le_pow_left₀ hlogn_pos.le hlogn_le (3 * p)
      _ = (6 * (p : ℝ)) ^ (3 * p) * (A : ℝ) ^ (3 * p) := mul_pow _ _ _
  have hA_gt : cAdaptive 3 ^ p * (6 * (p : ℝ)) ^ (3 * p) < (A : ℝ) := by
    have hceil : cAdaptive 3 ^ p * (6 * (p : ℝ)) ^ (3 * p) ≤ (B : ℝ) := Nat.le_ceil _
    have hBA : (B : ℝ) + 10 = (A : ℝ) := by dsimp only [A]; push_cast; ring
    linarith only [hceil, hBA]
  have hA_le_pow : (A : ℝ) ≤ (A : ℝ) ^ (3 * p) :=
    le_self_pow₀ (by exact_mod_cast (show 1 ≤ A by omega)) (by omega)
  have hden_lt_n : cAdaptive 3 ^ p * (Real.log (n : ℝ)) ^ (3 * p) < (n : ℝ) := by
    calc cAdaptive 3 ^ p * (Real.log (n : ℝ)) ^ (3 * p)
        ≤ cAdaptive 3 ^ p * ((6 * (p : ℝ)) ^ (3 * p) * (A : ℝ) ^ (3 * p)) :=
          mul_le_mul_of_nonneg_left hlog_pow (by positivity)
      _ = (cAdaptive 3 ^ p * (6 * (p : ℝ)) ^ (3 * p)) * (A : ℝ) ^ (3 * p) := by ring
      _ < (A : ℝ) * (A : ℝ) ^ (3 * p) := mul_lt_mul_of_pos_right hA_gt (by positivity)
      _ ≤ (A : ℝ) ^ (3 * p) * (A : ℝ) ^ (3 * p) :=
          mul_le_mul_of_nonneg_right hA_le_pow (by positivity)
      _ = (A : ℝ) ^ (3 * p + 3 * p) := (pow_add _ _ _).symm
      _ = (A : ℝ) ^ (6 * p) := by rw [show 3 * p + 3 * p = 6 * p by ring]
      _ = (n : ℝ) := hn_eq.symm
  have hpow : 1 / (cAdaptive 3 ^ p * (Real.log (n : ℝ)) ^ (3 * p)) ≤
      (16 * (p : ℝ) * (n : ℝ) / (ε' ^ 2 * m')) ^ p := by
    have heq : 1 / (cAdaptive 3 ^ p * (Real.log (n : ℝ)) ^ (3 * p)) =
        (1 / (cAdaptive 3 * (Real.log (n : ℝ)) ^ 3)) ^ p := by
      rw [div_pow, one_pow, mul_pow, ← pow_mul]
    rw [heq]
    exact pow_le_pow_left₀ (by positivity) hbase p
  calc (1 : ℝ)
      < (n : ℝ) * (1 / (cAdaptive 3 ^ p * (Real.log (n : ℝ)) ^ (3 * p))) := by
        rw [mul_one_div, one_lt_div (by positivity)]
        exact hden_lt_n
    _ ≤ (n : ℝ) * (16 * (p : ℝ) * (n : ℝ) / (ε' ^ 2 * m')) ^ p :=
        mul_le_mul_of_nonneg_left hpow hn_pos.le

/-- Lower bound `1 + 2 / adaptiveDenom t ≤ adaptiveStretchExp t` for all `t ≥ 3`. -/
theorem one_add_two_div_le_adaptiveStretchExp {t : ℕ} (ht : 3 ≤ t) :
    1 + 2 / (adaptiveDenom t : ℝ) ≤ adaptiveStretchExp t := by
  rw [adaptiveStretchExp_eq]
  have hd_pos : (0 : ℝ) < adaptiveDenom t := by
    rw [adaptiveDenom_eq]; split_ifs <;> positivity
  have hd_ge5 : (5 : ℝ) ≤ adaptiveDenom t := by
    rw [adaptiveDenom_eq]
    split_ifs <;> exact_mod_cast (by omega : 5 ≤ _)
  have ht3 : (3 : ℝ) ≤ t := by exact_mod_cast ht
  have hnum : (0 : ℝ) ≤ ((t : ℝ) - 2) * ((adaptiveDenom t : ℝ) - 1) - 4 := by
    nlinarith only [ht3, hd_ge5]
  have hdiff : adaptiveStretchExp t - (1 + 2 / (adaptiveDenom t : ℝ)) =
      (((t : ℝ) - 2) * ((adaptiveDenom t : ℝ) - 1) - 4) / (2 * (adaptiveDenom t : ℝ)) := by
    rw [adaptiveStretchExp_eq]; field_simp; ring
  rw [adaptiveStretchExp_eq] at hdiff
  have hnn : 0 ≤ (((t : ℝ) - 2) * ((adaptiveDenom t : ℝ) - 1) - 4) /
      (2 * (adaptiveDenom t : ℝ)) := div_nonneg hnum (by positivity)
  linarith only [hdiff, hnn]

/-- Elementary upper bound `Real.exp 100 ≤ 2 ^ 160`. -/
private theorem exp_100_le_two_pow_160 : Real.exp 100 ≤ (2 : ℝ) ^ (160 : ℕ) := by
  have he : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
  have h35 : (3 : ℝ) ^ (5 : ℕ) ≤ (2 : ℝ) ^ (8 : ℕ) := by norm_num
  calc Real.exp 100 = Real.exp ((100 : ℕ) * (1 : ℝ)) := by norm_num
    _ = (Real.exp 1) ^ (100 : ℕ) := Real.exp_nat_mul 1 100
    _ ≤ (3 : ℝ) ^ (100 : ℕ) := pow_le_pow_left₀ (Real.exp_pos 1).le he 100
    _ = ((3 : ℝ) ^ (5 : ℕ)) ^ (20 : ℕ) := by rw [← pow_mul]
    _ ≤ ((2 : ℝ) ^ (8 : ℕ)) ^ (20 : ℕ) := pow_le_pow_left₀ (by norm_num) h35 20
    _ = (2 : ℝ) ^ (160 : ℕ) := by rw [← pow_mul]

/-- Bound `8 * adaptiveLevelR t n ≤ n` whenever `3 ≤ t` and `32 * t ≤ n`. -/
theorem eight_mul_adaptiveLevelR_le {t n : ℕ} (ht : 3 ≤ t) (hn_big : 32 * t ≤ n) :
    8 * adaptiveLevelR t n ≤ n := by
  rw [adaptiveLevelR_eq]
  have hd_ge5 : 5 ≤ adaptiveDenom t := by rw [adaptiveDenom_eq]; split_ifs <;> omega
  have hd_pos : (0 : ℝ) < adaptiveDenom t := by exact_mod_cast (show 0 < adaptiveDenom t by omega)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hceil_le : (⌈(n : ℝ) ^ (1 / (adaptiveDenom t : ℝ))⌉₊ : ℝ) ≤
      2 * (n : ℝ) ^ (1 / (adaptiveDenom t : ℝ)) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / (adaptiveDenom t : ℝ)) :=
      Real.one_le_rpow hn_ge1 (by positivity)
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) ^ (1 / (adaptiveDenom t : ℝ)) by positivity)
    linarith only [h1, hlt]
  have h8ceil : 8 * ⌈(n : ℝ) ^ (1 / (adaptiveDenom t : ℝ))⌉₊ ≤ n := by
    have h1 : 8 * (⌈(n : ℝ) ^ (1 / (adaptiveDenom t : ℝ))⌉₊ : ℝ) ≤
        16 * (n : ℝ) ^ (1 / (adaptiveDenom t : ℝ)) := by linarith only [hceil_le]
    have hexp : 1 / (adaptiveDenom t : ℝ) ≤ (1 / 5 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd_ge5)
    have h2 : (16 : ℝ) * (n : ℝ) ^ (1 / (adaptiveDenom t : ℝ)) ≤ n := by
      have h32 : (32 : ℝ) ≤ n := by exact_mod_cast (show 32 ≤ n by omega)
      have h16_le : (16 : ℝ) ≤ (n : ℝ) ^ ((4 / 5 : ℝ)) := by
        calc (16 : ℝ) = ((32 : ℝ) ^ (4 : ℕ)) ^ ((1 / 5 : ℝ)) := by
              rw [show (32 : ℝ) ^ (4 : ℕ) = (16 : ℝ) ^ (5 : ℕ) by norm_num,
                ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          _ = (32 : ℝ) ^ ((4 / 5 : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ (n : ℝ) ^ ((4 / 5 : ℝ)) := Real.rpow_le_rpow (by norm_num) h32 (by norm_num)
      calc (16 : ℝ) * (n : ℝ) ^ (1 / (adaptiveDenom t : ℝ))
          ≤ (n : ℝ) ^ ((4 / 5 : ℝ)) * (n : ℝ) ^ ((1 / 5 : ℝ)) :=
            mul_le_mul h16_le (Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp)
              (by positivity) (by positivity)
        _ = (n : ℝ) ^ ((4 / 5 : ℝ) + (1 / 5 : ℝ)) := (Real.rpow_add hn_pos _ _).symm
        _ = n := by norm_num
    exact_mod_cast h1.trans h2
  have hmax : max t ⌈(n : ℝ) ^ (1 / (adaptiveDenom t : ℝ))⌉₊ ≤ n / 8 :=
    max_le (by omega) (by omega)
  omega

/-- Upper bound `adaptiveLevelR t n ≤ 2 * t * n ^ (1 / adaptiveDenom t)` for `1 ≤ t`, `1 ≤ n`. -/
theorem adaptiveLevelR_le_two_mul {t n : ℕ} (ht : 1 ≤ t) (hn : 1 ≤ n) :
    (adaptiveLevelR t n : ℝ) ≤ 2 * (t : ℝ) * (n : ℝ) ^ (1 / (adaptiveDenom t : ℝ)) := by
  rw [adaptiveLevelR_eq, Nat.cast_max]
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hrpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / (adaptiveDenom t : ℝ)) :=
    Real.one_le_rpow hn_ge1 (by positivity)
  have ht_ge1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  apply max_le
  · nlinarith only [ht_ge1, hrpow_ge1]
  · have hlt := Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) ^ (1 / (adaptiveDenom t : ℝ)) by positivity)
    nlinarith only [hlt, hrpow_ge1, ht_ge1]

/-! ### Core Per-Arity Refutation Helper for Theorem 11 (`main.tex:818-827`) -/

/-- Refutes a single lower-arity (`s < t`) weighted `s`-XOR scheme on `n ≥ 32 * t` variables to
accuracy `ε' = 1 / (2 ^ (3 * t + 1) * 8 * L)` with failure probability at most
`1 / (4 * (t + 1) * 4 ^ t * n)`. -/
theorem refute_adaptive_lower_scheme {s t n m' : ℕ}
    (ht : 3 ≤ t) (hn_big : 32 * t ≤ n) (hs : s < t) (hm' : 0 < m')
    {η : ℝ} (hη : 0 ≤ η) (hη_le : η ≤ adaptiveBias t n)
    {D' : PMF (Fin m' → Bool)} (hD' : IsSmallBias η D')
    (ψ : WeightedKXORScheme s n m')
    (hm'_ge : (2 : ℝ) ^ (1000 * t + 500) * cRefute ^ t *
      (n : ℝ) ^ (adaptiveStretchExp t) * (Real.log n) ^ 5 ≤ m') :
    let r := adaptiveLevelR t n
    let L := 4 * ⌈(r : ℝ) * Real.log n⌉₊
    let ε' := 1 / ((2 : ℝ) ^ (3 * t + 1) * (8 * (L : ℝ)))
    ∃ cert : (Fin m' → Bool) → Prop,
      (∀ b, cert b → ψ.val b ≤ ε') ∧
      (D'.toOuterMeasure {b | ¬cert b}).toReal ≤ 1 / (4 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t * n) := by
  intro r L ε'
  have hd_ge5 : 5 ≤ adaptiveDenom t := by rw [adaptiveDenom_eq]; split_ifs <;> omega
  have hd_pos : (0 : ℝ) < adaptiveDenom t := by exact_mod_cast (show 0 < adaptiveDenom t by omega)
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hm'R : (0 : ℝ) < m' := by exact_mod_cast hm'
  have hlogn_ge : (1 : ℝ) ≤ Real.log n := by
    have he : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log 3 := Real.log_le_log (Real.exp_pos 1) he
      _ ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast (show 3 ≤ n by omega))
  have hlogn_pos : 0 < Real.log n := by linarith only [hlogn_ge]
  have hr_ge_t : t ≤ r := le_max_left _ _
  have hr_le : (r : ℝ) ≤ 2 * (t : ℝ) * (n : ℝ) ^ (1 / (adaptiveDenom t : ℝ)) :=
    adaptiveLevelR_le_two_mul (by omega) (by omega)
  have hL_pos : 0 < L := by
    have : 0 < ⌈(r : ℝ) * Real.log n⌉₊ :=
      Nat.ceil_pos.mpr (mul_pos (by exact_mod_cast (show 0 < r by omega)) hlogn_pos)
    dsimp only [L]; omega
  have ht_le_2t : (t : ℝ) ≤ (2 : ℝ) ^ t := by exact_mod_cast Nat.lt_two_pow_self.le
  have hL_le : (L : ℝ) ≤
    (2 : ℝ) ^ (t + 4) * (n : ℝ) ^ (1 / (adaptiveDenom t : ℝ)) * Real.log n := by
    have h1 : (1 : ℝ) ≤ (r : ℝ) * Real.log n := by
      have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
      nlinarith only [hr1, hlogn_ge]
    have hceil : (⌈(r : ℝ) * Real.log n⌉₊ : ℝ) ≤ 2 * ((r : ℝ) * Real.log n) := by
      have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (r : ℝ) * Real.log n by linarith only [h1])
      linarith only [hlt, h1]
    have hL1 : (L : ℝ) ≤ 16 * (t : ℝ) * (n : ℝ) ^ (1 / (adaptiveDenom t : ℝ)) * Real.log n := by
      dsimp only [L]; push_cast
      nlinarith only [hceil, hr_le, hlogn_pos]
    calc (L : ℝ) ≤ 16 * (t : ℝ) * (n : ℝ) ^ (1 / (adaptiveDenom t : ℝ)) * Real.log n := hL1
      _ ≤ (2 : ℝ) ^ (4 : ℕ) * (2 : ℝ) ^ t * (n : ℝ) ^ (1 / (adaptiveDenom t : ℝ)) * Real.log n := by
          gcongr; norm_num
      _ = (2 : ℝ) ^ (t + 4) * (n : ℝ) ^ (1 / (adaptiveDenom t : ℝ)) * Real.log n := by
          rw [pow_add]; ring
  have hε'_pos : 0 < ε' := by dsimp only [ε']; positivity
  have hε'_le1 : ε' ≤ 1 := by
    dsimp only [ε']
    have hden : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * t + 1) * (8 * (L : ℝ)) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * t + 1) := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
      nlinarith only [h1, h2]
    exact div_le_one_of_le₀ hden (by positivity)
  have hinv_ε'_le : 1 / ε' ≤ (2 : ℝ) ^ (4 * t + 8) * (n : ℝ) ^ (1 / (adaptiveDenom t : ℝ)) *
      Real.log n := by
    dsimp only [ε']
    rw [one_div_one_div]
    calc (2 : ℝ) ^ (3 * t + 1) * (8 * (L : ℝ))
        ≤ (2 : ℝ) ^ (3 * t + 1) *
            (8 * ((2 : ℝ) ^ (t + 4) * (n : ℝ) ^ (1 / (adaptiveDenom t : ℝ)) * Real.log n)) := by
          gcongr
      _ = (2 : ℝ) ^ (4 * t + 8) * (n : ℝ) ^ (1 / (adaptiveDenom t : ℝ)) * Real.log n := by
          rw [show 4 * t + 8 = (3 * t + 1) + (t + 4) + 3 by omega, pow_add, pow_add]
          norm_num; ring
  have hD'_kw : ∀ ℓ : ℕ, IsKWiseSmallBias ℓ η D' := fun _ S hS _ ↦ hD' S hS
  let p : ℕ := ⌈(t : ℝ) * Real.log n⌉₊
  have hp_pos : 0 < p :=
    Nat.ceil_pos.mpr (mul_pos (by exact_mod_cast (show 0 < t by omega)) hlogn_pos)
  have hp_ge : (t : ℝ) * Real.log n ≤ p := Nat.le_ceil _
  have hp_le : (p : ℝ) ≤ 2 * (t : ℝ) * Real.log n := by
    have h1 : (1 : ℝ) ≤ (t : ℝ) * Real.log n := by
      have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
      nlinarith only [ht1, hlogn_ge]
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (t : ℝ) * Real.log n by linarith only [h1])
    linarith only [hlt, h1]
  have hη_part2 : η ≤ (2 * (n : ℝ)) ^ (-(t : ℤ)) * (cAlmost * ε') ^ (4 * p) := by
    rw [adaptiveBias_eq] at hη_le
    exact hη_le.trans (min_le_right _ _)
  -- Universal decay bound: `(2 * n) ^ t * exp(-100) ^ p ≤ 1 / (8 * (t + 1) * 4 ^ t * n)`
  have hdecay : (2 * (n : ℝ)) ^ t * (Real.exp (-100)) ^ p ≤
      1 / (8 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t * n) := by
    have hexp_split : (Real.exp (-100)) ^ p = (Real.exp (-50)) ^ p * (Real.exp (-50)) ^ p := by
      rw [← mul_pow, ← Real.exp_add]; norm_num
    have hpart1 : (Real.exp (-50)) ^ p ≤ (n : ℝ) ^ (-(50 * (t : ℝ))) :=
      exp_neg_mul_pow_le_rpow hn2 (a := 50) (by norm_num) hp_ge
    have hpart2 : (Real.exp (-50)) ^ p ≤ ((2 : ℝ) ^ (50 * t))⁻¹ := by
      have hp_ge_t : (t : ℝ) ≤ p := by
        have ht_nn : (0 : ℝ) ≤ t := by positivity
        nlinarith only [hp_ge, hlogn_ge, ht_nn]
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      calc (Real.exp (-50)) ^ p = Real.exp ((p : ℝ) * (-50)) := (Real.exp_nat_mul (-50) p).symm
        _ ≤ Real.exp ((t : ℝ) * (-50)) := Real.exp_le_exp.mpr (by linarith only [hp_ge_t])
        _ = (Real.exp ((50 * t : ℕ) * (1 : ℝ)))⁻¹ := by
            rw [← Real.exp_neg]; congr 1; push_cast; ring
        _ = ((Real.exp 1) ^ (50 * t))⁻¹ := by rw [Real.exp_nat_mul]
        _ ≤ ((2 : ℝ) ^ (50 * t))⁻¹ :=
            inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) he2 (50 * t))
    have hpow_n : (n : ℝ) ^ t * (n : ℝ) ^ (-(50 * (t : ℝ))) ≤ (n : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast (n : ℝ) t, ← Real.rpow_add hn_pos,
        ← Real.rpow_neg_one (n : ℝ)]
      apply Real.rpow_le_rpow_of_exponent_le hn_ge1
      have : (3 : ℝ) ≤ t := by exact_mod_cast ht
      linarith only [this]
    have hpow_2 : (2 : ℝ) ^ t * ((2 : ℝ) ^ (50 * t))⁻¹ ≤
        1 / (8 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t) := by
      have hrew : (2 : ℝ) ^ t * ((2 : ℝ) ^ (50 * t))⁻¹ = 1 / (2 : ℝ) ^ (49 * t) := by
        rw [show 50 * t = t + 49 * t by ring, pow_add, mul_inv]; field_simp
      rw [hrew]
      apply div_le_div_of_nonneg_left zero_le_one (by positivity)
      have ht1_le : ((t + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * t) := by
        have : t + 1 ≤ 2 ^ (2 * t) := (show t + 1 ≤ 2 * t by omega).trans Nat.lt_two_pow_self.le
        exact_mod_cast this
      calc 8 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t
          = (2 : ℝ) ^ (3 : ℕ) * ((t + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (2 : ℕ)) ^ t := by norm_num
        _ ≤ (2 : ℝ) ^ (3 : ℕ) * (2 : ℝ) ^ (2 * t) * (2 : ℝ) ^ (2 * t) := by
            rw [← pow_mul]; gcongr
        _ = (2 : ℝ) ^ (3 + 4 * t) := by rw [← pow_add, ← pow_add]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (49 * t) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc (2 * (n : ℝ)) ^ t * (Real.exp (-100)) ^ p
        = ((2 : ℝ) ^ t * (Real.exp (-50)) ^ p) * ((n : ℝ) ^ t * (Real.exp (-50)) ^ p) := by
          rw [mul_pow, hexp_split]; ring
      _ ≤ ((2 : ℝ) ^ t * ((2 : ℝ) ^ (50 * t))⁻¹) * ((n : ℝ) ^ t * (n : ℝ) ^ (-(50 * (t : ℝ)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpart2 (by positivity))
            (mul_le_mul_of_nonneg_left hpart1 (by positivity)) (by positivity) (by positivity)
      _ ≤ (1 / (8 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t)) * (n : ℝ)⁻¹ :=
          mul_le_mul hpow_2 hpow_n (by positivity) (by positivity)
      _ = 1 / (8 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t * n) := by field_simp
  -- Universal bias bound: `(2 * n) ^ t * η * (64 / ε' ^ 2) ^ (2 * p) ≤ 1 / (8 * (t + 1) * 4 ^ t *
  -- n)`
  have hbias_all : (2 * (n : ℝ)) ^ t * η * (64 / ε' ^ 2) ^ (2 * p) ≤
      1 / (8 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t * n) := by
    have hcancel : (2 * (n : ℝ)) ^ t * ((2 * (n : ℝ)) ^ (-(t : ℤ)) * (cAlmost * ε') ^ (4 * p)) *
          (64 / ε' ^ 2) ^ (2 * p) = (8 * cAlmost) ^ (4 * p) := by
      have h1 : (2 * (n : ℝ)) ^ t * (2 * (n : ℝ)) ^ (-(t : ℤ)) = 1 := by
        rw [_root_.zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
      have h2 : (64 / ε' ^ 2) ^ (2 * p) = (8 / ε') ^ (4 * p) := by
        have hsq : (64 / ε' ^ 2) = (8 / ε') ^ 2 := by rw [div_pow (8 : ℝ) ε' 2]; norm_num
        rw [hsq, ← pow_mul]; congr 1; ring
      calc _ = ((2 * (n : ℝ)) ^ t * (2 * (n : ℝ)) ^ (-(t : ℤ))) *
              ((cAlmost * ε') ^ (4 * p) * (8 / ε') ^ (4 * p)) := by rw [h2]; ring
        _ = ((cAlmost * ε') * (8 / ε')) ^ (4 * p) := by rw [h1, one_mul, ← mul_pow]
        _ = (8 * cAlmost) ^ (4 * p) := by congr 1; field_simp
    have h8c : 8 * cAlmost ≤ Real.exp (-100) := by
      rw [cAlmost_eq]
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      have h8 : (8 : ℝ) ≤ Real.exp 3 := by
        calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
          _ ≤ (Real.exp 1) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) he1 3
          _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      calc 8 * Real.exp (-2000) ≤ Real.exp 3 * Real.exp (-2000) := by gcongr
        _ = Real.exp (-1997) := by rw [← Real.exp_add]; norm_num
        _ ≤ Real.exp (-100) := Real.exp_le_exp.mpr (by norm_num)
    have h2n1 : (1 : ℝ) ≤ (2 * (n : ℝ)) ^ t := one_le_pow₀ (by linarith only [hn_ge1])
    calc (2 * (n : ℝ)) ^ t * η * (64 / ε' ^ 2) ^ (2 * p)
        ≤ (2 * (n : ℝ)) ^ t * ((2 * (n : ℝ)) ^ (-(t : ℤ)) * (cAlmost * ε') ^ (4 * p)) *
            (64 / ε' ^ 2) ^ (2 * p) := by gcongr
      _ = (8 * cAlmost) ^ (4 * p) := hcancel
      _ ≤ (Real.exp (-100)) ^ (4 * p) :=
          pow_le_pow_left₀ (by rw [cAlmost_eq]; positivity) h8c (4 * p)
      _ ≤ (Real.exp (-100)) ^ p :=
          pow_le_pow_of_le_one (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by norm_num))
            (by omega)
      _ = 1 * (Real.exp (-100)) ^ p := (one_mul _).symm
      _ ≤ (2 * (n : ℝ)) ^ t * (Real.exp (-100)) ^ p :=
          mul_le_mul_of_nonneg_right h2n1 (by positivity)
      _ ≤ 1 / (8 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t * n) := hdecay
  have hsq_rpow : ((n : ℝ) ^ (1 / (adaptiveDenom t : ℝ))) ^ 2 =
      (n : ℝ) ^ (2 / (adaptiveDenom t : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; ring
  have hcR1 : (1 : ℝ) ≤ cRefute ^ t := by rw [cRefute_eq]; exact one_le_pow₀ (by norm_num)
  have hlog35 : (Real.log n) ^ 3 ≤ (Real.log n) ^ 5 := pow_le_pow_right₀ hlogn_ge (by norm_num)
  have hsum_half : 1 / (8 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t * n) +
      1 / (8 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t * n) =
      1 / (4 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t * n) := by ring
  have h2eps_le_64 : (2 / ε') ^ (2 * p) ≤ (64 / ε' ^ 2) ^ (2 * p) := by
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_div_iff₀ hε'_pos (pow_pos hε'_pos 2)]
    nlinarith only [hε'_pos, hε'_le1]
  -- Dispatch `s = 0`, `s = 1`, even `s = 2q`, odd `s ≥ 3`
  by_cases hs0 : s = 0
  · subst hs0
    refine ⟨fun b ↦ ψ.val b ≤ ε', fun _ h ↦ h, ?_⟩
    have hset : {b : Fin m' → Bool | ¬(ψ.val b ≤ ε')} = {b | ε' < ψ.val b} := by
      ext b; simp [not_le]
    rw [hset]
    have hprob := refute_zero_xor_prob hm' hp_pos hε'_pos hη (hD'_kw (2 * p)) ψ
    have hrat : 4 * (p : ℝ) / (ε' ^ 2 * (m' : ℝ)) ≤ Real.exp (-100) := by
      have h1 : (n : ℝ) ^ (2 / (adaptiveDenom t : ℝ)) ≤ (n : ℝ) ^ (adaptiveStretchExp t) := by
        apply Real.rpow_le_rpow_of_exponent_le hn_ge1
        have := one_add_two_div_le_adaptiveStretchExp ht
        linarith only [this]
      have hnum : 4 * (p : ℝ) * (1 / ε') ^ 2 * Real.exp 100 ≤ (m' : ℝ) := by
        calc 4 * (p : ℝ) * (1 / ε') ^ 2 * Real.exp 100
            ≤ 4 * (2 * (t : ℝ) * Real.log n) *
                ((2 : ℝ) ^ (4 * t + 8) * (n : ℝ) ^ (1 / (adaptiveDenom t : ℝ)) * Real.log n) ^ 2 *
                (2 : ℝ) ^ (160 : ℕ) := by gcongr; exact exp_100_le_two_pow_160
          _ = 8 * (t : ℝ) * ((2 : ℝ) ^ (4 * t + 8)) ^ 2 * (2 : ℝ) ^ (160 : ℕ) *
                ((n : ℝ) ^ (1 / (adaptiveDenom t : ℝ))) ^ 2 * (Real.log n) ^ 3 := by ring
          _ ≤ (2 : ℝ) ^ (3 : ℕ) * (2 : ℝ) ^ t * (2 : ℝ) ^ (8 * t + 16) * (2 : ℝ) ^ (160 : ℕ) *
                (n : ℝ) ^ (adaptiveStretchExp t) * (Real.log n) ^ 5 := by
                rw [hsq_rpow, ← pow_mul, show (4 * t + 8) * 2 = 8 * t + 16 by ring]
                gcongr; norm_num
          _ = (2 : ℝ) ^ (9 * t + 179) * (n : ℝ) ^ (adaptiveStretchExp t) * (Real.log n) ^ 5 := by
                rw [← pow_add, ← pow_add, ← pow_add]; congr 3; ring
          _ ≤ (2 : ℝ) ^ (1000 * t + 500) * cRefute ^ t *
                (n : ℝ) ^ (adaptiveStretchExp t) * (Real.log n) ^ 5 := by
                have hpow : (2 : ℝ) ^ (9 * t + 179) ≤ (2 : ℝ) ^ (1000 * t + 500) * cRefute ^ t :=
                  (pow_le_pow_right₀ (by norm_num) (by omega)).trans
                    (le_mul_of_one_le_right (by positivity) hcR1)
                gcongr
          _ ≤ m' := hm'_ge
      rw [Real.exp_neg, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (Real.exp_pos 100)]
      have heq : 4 * (p : ℝ) * (1 / ε') ^ 2 * Real.exp 100 =
          (4 * (p : ℝ) * Real.exp 100) / ε' ^ 2 := by field_simp
      rw [heq, div_le_iff₀ (pow_pos hε'_pos 2)] at hnum
      linarith only [hnum]
    have ht1 : (4 * (p : ℝ) / (ε' ^ 2 * (m' : ℝ))) ^ p ≤
        1 / (8 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t * n) := by
      have h2n1 : (1 : ℝ) ≤ (2 * (n : ℝ)) ^ t := one_le_pow₀ (by linarith only [hn_ge1])
      calc (4 * (p : ℝ) / (ε' ^ 2 * (m' : ℝ))) ^ p
          ≤ (Real.exp (-100)) ^ p := pow_le_pow_left₀ (by positivity) hrat p
        _ = 1 * (Real.exp (-100)) ^ p := (one_mul _).symm
        _ ≤ (2 * (n : ℝ)) ^ t * (Real.exp (-100)) ^ p :=
            mul_le_mul_of_nonneg_right h2n1 (by positivity)
        _ ≤ 1 / (8 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t * n) := hdecay
    have ht2 : η / ε' ^ (2 * p) ≤ 1 / (8 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t * n) := by
      have h2n1 : (1 : ℝ) ≤ (2 * (n : ℝ)) ^ t := one_le_pow₀ (by linarith only [hn_ge1])
      have h1 : η / ε' ^ (2 * p) ≤ (2 * (n : ℝ)) ^ t * η * (64 / ε' ^ 2) ^ (2 * p) := by
        have hstep : η / ε' ^ (2 * p) ≤ η * (2 / ε') ^ (2 * p) := by
          rw [div_pow (2 : ℝ) ε' (2 * p), mul_div_assoc']
          apply div_le_div_of_nonneg_right _ (by positivity)
          have : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * p) := one_le_pow₀ (by norm_num)
          nlinarith only [hη, this]
        calc η / ε' ^ (2 * p) ≤ η * (2 / ε') ^ (2 * p) := hstep
          _ ≤ ((2 * (n : ℝ)) ^ t * η) * (64 / ε' ^ 2) ^ (2 * p) :=
              mul_le_mul (le_mul_of_one_le_left hη h2n1) h2eps_le_64 (by positivity) (by positivity)
      exact h1.trans hbias_all
    linarith only [hprob, ht1, ht2, hsum_half]
  · by_cases hs1 : s = 1
    · subst hs1
      refine ⟨fun b ↦ ψ.val b ≤ ε', fun _ h ↦ h, ?_⟩
      have hset : {b : Fin m' → Bool | ¬(ψ.val b ≤ ε')} = {b | ε' < ψ.val b} := by
        ext b; simp [not_le]
      rw [hset]
      have hprob := refute_one_xor_prob (by omega) hm' hp_pos hε'_pos hη (hD'_kw (2 * p)) ψ
      have hrat : 16 * (p : ℝ) * (n : ℝ) / (ε' ^ 2 * (m' : ℝ)) ≤ Real.exp (-100) := by
        have h1 : (n : ℝ) * (n : ℝ) ^ (2 / (adaptiveDenom t : ℝ)) ≤
            (n : ℝ) ^ (adaptiveStretchExp t) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn_pos]
          exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (one_add_two_div_le_adaptiveStretchExp ht)
        have hnum : 16 * (p : ℝ) * (n : ℝ) * (1 / ε') ^ 2 * Real.exp 100 ≤ (m' : ℝ) := by
          calc 16 * (p : ℝ) * (n : ℝ) * (1 / ε') ^ 2 * Real.exp 100
              ≤ 16 * (2 * (t : ℝ) * Real.log n) * (n : ℝ) *
                  ((2 : ℝ) ^ (4 * t + 8) * (n : ℝ) ^ (1 / (adaptiveDenom t : ℝ)) * Real.log n) ^ 2 *
                  (2 : ℝ) ^ (160 : ℕ) := by gcongr; exact exp_100_le_two_pow_160
            _ = 32 * (t : ℝ) * ((2 : ℝ) ^ (4 * t + 8)) ^ 2 * (2 : ℝ) ^ (160 : ℕ) *
                  ((n : ℝ) * ((n : ℝ) ^ (1 / (adaptiveDenom t : ℝ))) ^ 2) * (Real.log n) ^ 3 := by
                ring
            _ ≤ (2 : ℝ) ^ (5 : ℕ) * (2 : ℝ) ^ t * (2 : ℝ) ^ (8 * t + 16) * (2 : ℝ) ^ (160 : ℕ) *
                  (n : ℝ) ^ (adaptiveStretchExp t) * (Real.log n) ^ 5 := by
                  rw [hsq_rpow, ← pow_mul, show (4 * t + 8) * 2 = 8 * t + 16 by ring]
                  gcongr; norm_num
            _ = (2 : ℝ) ^ (9 * t + 181) * (n : ℝ) ^ (adaptiveStretchExp t) * (Real.log n) ^ 5 := by
                  rw [← pow_add, ← pow_add, ← pow_add]; congr 3; ring
            _ ≤ (2 : ℝ) ^ (1000 * t + 500) * cRefute ^ t *
                  (n : ℝ) ^ (adaptiveStretchExp t) * (Real.log n) ^ 5 := by
                  have hpow : (2 : ℝ) ^ (9 * t + 181) ≤ (2 : ℝ) ^ (1000 * t + 500) * cRefute ^ t :=
                    (pow_le_pow_right₀ (by norm_num) (by omega)).trans
                      (le_mul_of_one_le_right (by positivity) hcR1)
                  gcongr
            _ ≤ m' := hm'_ge
        rw [Real.exp_neg, div_le_iff₀ (by positivity), inv_mul_eq_div,
          le_div_iff₀ (Real.exp_pos 100)]
        have heq : 16 * (p : ℝ) * (n : ℝ) * (1 / ε') ^ 2 * Real.exp 100 =
            (16 * (p : ℝ) * (n : ℝ) * Real.exp 100) / ε' ^ 2 := by field_simp
        rw [heq, div_le_iff₀ (pow_pos hε'_pos 2)] at hnum
        linarith only [hnum]
      have hn_le_2nt : (n : ℝ) ≤ (2 * (n : ℝ)) ^ t := by
        calc (n : ℝ) ≤ 2 * (n : ℝ) := by linarith only [hn_pos]
          _ ≤ (2 * (n : ℝ)) ^ t := le_self_pow₀ (by linarith only [hn_ge1]) (by omega)
      have ht1 : (n : ℝ) * (16 * (p : ℝ) * (n : ℝ) / (ε' ^ 2 * (m' : ℝ))) ^ p ≤
          1 / (8 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t * n) := by
        calc (n : ℝ) * (16 * (p : ℝ) * (n : ℝ) / (ε' ^ 2 * (m' : ℝ))) ^ p
            ≤ (2 * (n : ℝ)) ^ t * (Real.exp (-100)) ^ p :=
              mul_le_mul hn_le_2nt (pow_le_pow_left₀ (by positivity) hrat p)
                (by positivity) (by positivity)
          _ ≤ 1 / (8 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t * n) := hdecay
      have ht2 : (n : ℝ) * (η * (2 / ε') ^ (2 * p)) ≤
          1 / (8 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t * n) := by
        rw [← mul_assoc]
        exact (mul_le_mul (mul_le_mul_of_nonneg_right hn_le_2nt hη) h2eps_le_64
          (by positivity) (by positivity)).trans hbias_all
      rw [mul_add] at hprob
      linarith only [hprob, ht1, ht2, hsum_half]
    · by_cases heven : Even s
      · -- Even `s = 2 * q < t` at level `r₀ = q` via `evenKikuchi_refute_at_min_level`
        obtain ⟨q, hsq⟩ := heven
        have hsq2 : s = 2 * q := by omega
        subst hsq2
        have hq1 : 1 ≤ q := by omega
        have hexp_even : (q : ℝ) + 2 / (adaptiveDenom t : ℝ) ≤ adaptiveStretchExp t := by
          have hq_le : (q : ℝ) ≤ ((t : ℝ) - 1) / 2 := by
            have hR : 2 * (q : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by
              exact_mod_cast (show 2 * q ≤ t - 1 by omega)
            rw [Nat.cast_sub (by omega), Nat.cast_one] at hR
            linarith only [hR]
          have hd_le_t6 : (t : ℝ) + 2 ≤ adaptiveDenom t := by
            rw [adaptiveDenom_eq]; split_ifs <;> exact_mod_cast (by omega)
          have hgoal : ((t : ℝ) - 1) / 2 + 2 / (adaptiveDenom t : ℝ) ≤ adaptiveStretchExp t := by
            rw [adaptiveStretchExp_eq]
            have hdiff : ((t : ℝ) / 2 - ((t : ℝ) - 2) / (2 * (adaptiveDenom t : ℝ))) -
                (((t : ℝ) - 1) / 2 + 2 / (adaptiveDenom t : ℝ)) =
                ((adaptiveDenom t : ℝ) - ((t : ℝ) + 2)) / (2 * (adaptiveDenom t : ℝ)) := by
              field_simp; ring
            have hnn : 0 ≤ ((adaptiveDenom t : ℝ) - ((t : ℝ) + 2)) /
                (2 * (adaptiveDenom t : ℝ)) :=
              div_nonneg (by linarith only [hd_le_t6]) (by positivity)
            linarith only [hdiff, hnn]
          linarith only [hq_le, hgoal]
        have hn_comb : (n : ℝ) ^ q * (n : ℝ) ^ (2 / (adaptiveDenom t : ℝ)) ≤
            (n : ℝ) ^ (adaptiveStretchExp t) := by
          rw [← Real.rpow_natCast (n : ℝ) q, ← Real.rpow_add hn_pos]
          exact Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_even
        have hnum_even : 16 * (p : ℝ) * (n : ℝ) ^ q * (1 / ε') ^ 2 * Real.exp 100 ≤ m' := by
          calc 16 * (p : ℝ) * (n : ℝ) ^ q * (1 / ε') ^ 2 * Real.exp 100
              ≤ 16 * (2 * (t : ℝ) * Real.log n) * (n : ℝ) ^ q *
                  ((2 : ℝ) ^ (4 * t + 8) * (n : ℝ) ^ (1 / (adaptiveDenom t : ℝ)) * Real.log n) ^ 2 *
                  (2 : ℝ) ^ (160 : ℕ) := by gcongr; exact exp_100_le_two_pow_160
            _ = 32 * (t : ℝ) * ((2 : ℝ) ^ (4 * t + 8)) ^ 2 * (2 : ℝ) ^ (160 : ℕ) *
                  ((n : ℝ) ^ q * ((n : ℝ) ^ (1 / (adaptiveDenom t : ℝ))) ^ 2) *
                  (Real.log n) ^ 3 := by ring
            _ ≤ (2 : ℝ) ^ (5 : ℕ) * (2 : ℝ) ^ t * (2 : ℝ) ^ (8 * t + 16) * (2 : ℝ) ^ (160 : ℕ) *
                  (n : ℝ) ^ (adaptiveStretchExp t) * (Real.log n) ^ 5 := by
                  rw [hsq_rpow, ← pow_mul, show (4 * t + 8) * 2 = 8 * t + 16 by ring]
                  gcongr; norm_num
            _ = (2 : ℝ) ^ (9 * t + 181) * (n : ℝ) ^ (adaptiveStretchExp t) * (Real.log n) ^ 5 := by
                  rw [← pow_add, ← pow_add, ← pow_add]; congr 3; ring
            _ ≤ (2 : ℝ) ^ (1000 * t + 500) * cRefute ^ t *
                  (n : ℝ) ^ (adaptiveStretchExp t) * (Real.log n) ^ 5 := by
                  have hpow : (2 : ℝ) ^ (9 * t + 181) ≤ (2 : ℝ) ^ (1000 * t + 500) * cRefute ^ t :=
                    (pow_le_pow_right₀ (by norm_num) (by omega)).trans
                      (le_mul_of_one_le_right (by positivity) hcR1)
                  gcongr
            _ ≤ m' := hm'_ge
        have hpm : (p : ℝ) * (n : ℝ) ^ q ≤ m' := by
          have h1 : (1 : ℝ) ≤ 16 * (1 / ε') ^ 2 * Real.exp 100 := by
            have h16 : (1 : ℝ) ≤ 16 := by norm_num
            have hinv1 : (1 : ℝ) ≤ 1 / ε' := (one_le_div hε'_pos).mpr hε'_le1
            have he1 : (1 : ℝ) ≤ Real.exp 100 := Real.one_le_exp (by norm_num)
            have hsq1 : (1 : ℝ) ≤ (1 / ε') ^ 2 := one_le_pow₀ hinv1
            nlinarith only [h16, hsq1, he1]
          calc (p : ℝ) * (n : ℝ) ^ q = ((p : ℝ) * (n : ℝ) ^ q) * 1 := (mul_one _).symm
            _ ≤ ((p : ℝ) * (n : ℝ) ^ q) * (16 * (1 / ε') ^ 2 * Real.exp 100) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = 16 * (p : ℝ) * (n : ℝ) ^ q * (1 / ε') ^ 2 * Real.exp 100 := by ring
            _ ≤ m' := hnum_even
        obtain ⟨hsound, hfail⟩ := evenKikuchi_refute_at_min_level hq1 (by omega) hm' hp_pos hε'_pos
          hη (hD'_kw (2 * p)) ψ hpm
        refine ⟨_, hsound, ?_⟩
        have hrat : 16 * (p : ℝ) * (n : ℝ) ^ q / (ε' ^ 2 * (m' : ℝ)) ≤ Real.exp (-100) := by
          rw [Real.exp_neg, div_le_iff₀ (by positivity), inv_mul_eq_div,
            le_div_iff₀ (Real.exp_pos 100)]
          have heq : 16 * (p : ℝ) * (n : ℝ) ^ q * (1 / ε') ^ 2 * Real.exp 100 =
              (16 * (p : ℝ) * (n : ℝ) ^ q * Real.exp 100) / ε' ^ 2 := by field_simp
          rw [heq, div_le_iff₀ (pow_pos hε'_pos 2)] at hnum_even
          linarith only [hnum_even]
        have hnq_le : (n : ℝ) ^ q ≤ (2 * (n : ℝ)) ^ t := by
          calc (n : ℝ) ^ q ≤ (n : ℝ) ^ t := pow_le_pow_right₀ hn_ge1 (by omega)
            _ ≤ (2 * (n : ℝ)) ^ t := pow_le_pow_left₀ hn_pos.le (by linarith only [hn_pos]) t
        have ht1 : (n : ℝ) ^ q * (16 * (p : ℝ) * (n : ℝ) ^ q / (ε' ^ 2 * (m' : ℝ))) ^ p ≤
            1 / (8 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t * n) := by
          calc (n : ℝ) ^ q * (16 * (p : ℝ) * (n : ℝ) ^ q / (ε' ^ 2 * (m' : ℝ))) ^ p
              ≤ (2 * (n : ℝ)) ^ t * (Real.exp (-100)) ^ p :=
                mul_le_mul hnq_le (pow_le_pow_left₀ (by positivity) hrat p)
                  (by positivity) (by positivity)
            _ ≤ 1 / (8 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t * n) := hdecay
        have ht2 : η * (n : ℝ) ^ q / (ε' / 2) ^ (2 * p) ≤
            1 / (8 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t * n) := by
          have heq : η * (n : ℝ) ^ q / (ε' / 2) ^ (2 * p) =
              ((n : ℝ) ^ q * η) * (2 / ε') ^ (2 * p) := by
            rw [div_pow ε' (2 : ℝ) (2 * p), div_pow (2 : ℝ) ε' (2 * p)]; field_simp
          rw [heq]
          exact (mul_le_mul (mul_le_mul_of_nonneg_right hnq_le hη) h2eps_le_64
            (by positivity) (by positivity)).trans hbias_all
        linarith only [hfail, ht1, ht2, hsum_half]
      · -- Odd `s ≥ 3` (`s < t`) at level `r₀ = s - 1` via `oddKikuchi_refute_flexible`
        have hs3 : 3 ≤ s := by
          by_contra hlt
          have : s = 2 := by omega
          exact heven ⟨1, by omega⟩
        let r₀ : ℕ := s - 1
        have hr0_ge2 : 2 ≤ r₀ := by dsimp only [r₀]; omega
        have hr0_ge1 : (1 : ℝ) ≤ r₀ := by exact_mod_cast (show 1 ≤ r₀ by omega)
        have hexp_odd : (s : ℝ) / 2 + 4 / (adaptiveDenom t : ℝ) ≤ adaptiveStretchExp t := by
          rw [adaptiveStretchExp_eq]
          by_cases hte : Even t
          · have hd_eq : (adaptiveDenom t : ℝ) = (t : ℝ) + 6 := by
              rw [adaptiveDenom_eq, ite_eq_left hte]; push_cast; ring
            have hs_le : (s : ℝ) ≤ (t : ℝ) - 1 := by
              have hR : (s : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (show s ≤ t - 1 by omega)
              rw [Nat.cast_sub (by omega), Nat.cast_one] at hR
              exact hR
            rw [hd_eq]
            have hident : ((t : ℝ) - 1) / 2 + 4 / ((t : ℝ) + 6) =
                (t : ℝ) / 2 - ((t : ℝ) - 2) / (2 * ((t : ℝ) + 6)) := by
              have hne : (t : ℝ) + 6 ≠ 0 := by positivity
              field_simp; ring
            linarith only [hs_le, hident]
          · have hs_le2 : s ≤ t - 2 := by
              by_contra hgt
              have hseq : s = t - 1 := by omega
              obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hte
              exact heven ⟨k, by omega⟩
            have hs_le : (s : ℝ) ≤ (t : ℝ) - 2 := by
              have hR : (s : ℝ) ≤ ((t - 2 : ℕ) : ℝ) := by exact_mod_cast hs_le2
              rw [Nat.cast_sub (by omega), Nat.cast_ofNat] at hR
              exact hR
            have hd_eq : (adaptiveDenom t : ℝ) = (t : ℝ) + 2 := by
              rw [adaptiveDenom_eq, ite_eq_right hte]; push_cast; ring
            rw [hd_eq]
            have ht3R : (3 : ℝ) ≤ t := by exact_mod_cast ht
            have hdiff : ((t : ℝ) / 2 - ((t : ℝ) - 2) / (2 * ((t : ℝ) + 2))) -
                (((t : ℝ) - 2) / 2 + 4 / ((t : ℝ) + 2)) =
                ((t : ℝ) - 2) / (2 * ((t : ℝ) + 2)) := by
              have hne : (t : ℝ) + 2 ≠ 0 := by positivity
              field_simp; ring
            have hnn : 0 ≤ ((t : ℝ) - 2) / (2 * ((t : ℝ) + 2)) :=
              div_nonneg (by linarith only [ht3R]) (by positivity)
            linarith only [hs_le, hdiff, hnn]
        have hpow4 : ((n : ℝ) ^ (1 / (adaptiveDenom t : ℝ))) ^ 4 =
            (n : ℝ) ^ (4 / (adaptiveDenom t : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; ring
        have hnr0_le : ((n : ℝ) / r₀) ^ ((s : ℝ) / 2) ≤ (n : ℝ) ^ ((s : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) (div_le_self hn_pos.le hr0_ge1) (by positivity)
        have hnr0_sub : (n : ℝ) * ((n : ℝ) / r₀) ^ ((s : ℝ) / 2 - 1) ≤ (n : ℝ) ^ ((s : ℝ) / 2) := by
          have hexp_nn : (0 : ℝ) ≤ (s : ℝ) / 2 - 1 := by
            have : (3 : ℝ) ≤ s := by exact_mod_cast hs3
            linarith only [this]
          calc (n : ℝ) * ((n : ℝ) / r₀) ^ ((s : ℝ) / 2 - 1)
              ≤ (n : ℝ) * (n : ℝ) ^ ((s : ℝ) / 2 - 1) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (by positivity) (div_le_self hn_pos.le hr0_ge1) hexp_nn)
                  hn_pos.le
            _ = (n : ℝ) ^ ((s : ℝ) / 2) := by
                conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
                rw [← Real.rpow_add hn_pos]; congr 1; ring
        have hn_comb4 : (n : ℝ) ^ ((s : ℝ) / 2) * (n : ℝ) ^ (4 / (adaptiveDenom t : ℝ)) ≤
            (n : ℝ) ^ (adaptiveStretchExp t) := by
          rw [← Real.rpow_add hn_pos]
          exact Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_odd
        have hm_left : (n : ℝ) * (2 * ((max 2 ⌈64 / ε' ^ 2⌉₊ : ℕ) : ℝ) *
            ((n : ℝ) / r₀) ^ ((s : ℝ) / 2 - 1)) ≤ (ε' / 8) * (m' : ℝ) := by
          have hτ_le : ((max 2 ⌈64 / ε' ^ 2⌉₊ : ℕ) : ℝ) ≤ 66 * (1 / ε') ^ 2 := by
            have hceil : (⌈64 / ε' ^ 2⌉₊ : ℝ) ≤ 64 / ε' ^ 2 + 1 :=
              (Nat.ceil_lt_add_one (by positivity)).le
            have hinv1 : (1 : ℝ) ≤ (1 / ε') ^ 2 := one_le_pow₀ ((one_le_div hε'_pos).mpr hε'_le1)
            have h64 : 64 / ε' ^ 2 = 64 * (1 / ε') ^ 2 := by field_simp
            have hmax : ((max 2 ⌈64 / ε' ^ 2⌉₊ : ℕ) : ℝ) = max (2 : ℝ) (⌈64 / ε' ^ 2⌉₊ : ℝ) := by
              push_cast; rfl
            rw [hmax]
            apply max_le
            · nlinarith only [hinv1]
            · linarith only [hceil, h64, hinv1]
          have hinv3_le : (1 / ε') ^ 3 ≤ (1 / ε') ^ 4 :=
            pow_le_pow_right₀ ((one_le_div hε'_pos).mpr hε'_le1) (by norm_num)
          have hlog45 : (Real.log n) ^ 4 ≤ (Real.log n) ^ 5 :=
            pow_le_pow_right₀ hlogn_ge (by norm_num)
          have hmul : (8 / ε') * ((n : ℝ) * (2 * ((max 2 ⌈64 / ε' ^ 2⌉₊ : ℕ) : ℝ) *
              ((n : ℝ) / r₀) ^ ((s : ℝ) / 2 - 1))) ≤ m' := by
            calc (8 / ε') * ((n : ℝ) * (2 * ((max 2 ⌈64 / ε' ^ 2⌉₊ : ℕ) : ℝ) *
                    ((n : ℝ) / r₀) ^ ((s : ℝ) / 2 - 1)))
                = 16 * (1 / ε') * ((max 2 ⌈64 / ε' ^ 2⌉₊ : ℕ) : ℝ) *
                    ((n : ℝ) * ((n : ℝ) / r₀) ^ ((s : ℝ) / 2 - 1)) := by ring
              _ ≤ 16 * (1 / ε') * (66 * (1 / ε') ^ 2) * (n : ℝ) ^ ((s : ℝ) / 2) := by gcongr
              _ = 1056 * (1 / ε') ^ 3 * (n : ℝ) ^ ((s : ℝ) / 2) := by ring
              _ ≤ (2 : ℝ) ^ (11 : ℕ) * (1 / ε') ^ 4 * (n : ℝ) ^ ((s : ℝ) / 2) := by
                  gcongr; norm_num
              _ ≤ (2 : ℝ) ^ (11 : ℕ) *
                    ((2 : ℝ) ^ (4 * t +
                      8) * (n : ℝ) ^ (1 / (adaptiveDenom t : ℝ)) * Real.log n) ^ 4 *
                    (n : ℝ) ^ ((s : ℝ) / 2) := by gcongr
              _ = (2 : ℝ) ^ (11 : ℕ) * ((2 : ℝ) ^ (4 * t + 8)) ^ 4 *
                    ((n : ℝ) ^ ((s : ℝ) / 2) * ((n : ℝ) ^ (1 / (adaptiveDenom t : ℝ))) ^ 4) *
                    (Real.log n) ^ 4 := by ring
              _ ≤ (2 : ℝ) ^ (16 * t +
                43) * (n : ℝ) ^ (adaptiveStretchExp t) * (Real.log n) ^ 5 := by
                    rw [hpow4, ← pow_mul, ← pow_add, show 11 + (4 * t + 8) * 4 =
                      16 * t + 43 by ring]
                    gcongr
              _ ≤ (2 : ℝ) ^ (1000 * t + 500) * cRefute ^ t *
                    (n : ℝ) ^ (adaptiveStretchExp t) * (Real.log n) ^ 5 := by
                    have hpow : (2 : ℝ) ^ (16 * t + 43) ≤
                        (2 : ℝ) ^ (1000 * t + 500) * cRefute ^ t :=
                      (pow_le_pow_right₀ (by norm_num) (by omega)).trans
                        (le_mul_of_one_le_right (by positivity) hcR1)
                    gcongr
              _ ≤ m' := hm'_ge
          have heq : (8 / ε') * ((n : ℝ) * (2 * ((max 2 ⌈64 / ε' ^ 2⌉₊ : ℕ) : ℝ) *
              ((n : ℝ) / r₀) ^ ((s : ℝ) / 2 - 1))) =
              ((n : ℝ) * (2 * ((max 2 ⌈64 / ε' ^ 2⌉₊ : ℕ) : ℝ) *
                ((n : ℝ) / r₀) ^ ((s : ℝ) / 2 - 1))) / (ε' / 8) := by field_simp
          rw [heq, div_le_iff₀ (by positivity)] at hmul
          linarith only [hmul]
        have hnum_odd : 32 * (p : ℝ) * (256 * (288 : ℝ) ^ s) * (s : ℝ) *
            ((n : ℝ) / r₀) ^ ((s : ℝ) / 2) * (4096 / ε' ^ 4) * Real.exp 100 ≤ m' := by
          have hs_le_2t : (s : ℝ) ≤ (2 : ℝ) ^ t := by
            exact_mod_cast ((show s ≤ t by omega).trans Nat.lt_two_pow_self.le)
          have h288 : (288 : ℝ) ^ s ≤ (2 : ℝ) ^ (9 * t) := by
            calc (288 : ℝ) ^ s ≤ (512 : ℝ) ^ s := pow_le_pow_left₀ (by norm_num) (by norm_num) s
              _ ≤ (512 : ℝ) ^ t := pow_le_pow_right₀ (by norm_num) (by omega)
              _ = ((2 : ℝ) ^ (9 : ℕ)) ^ t := by norm_num
              _ = (2 : ℝ) ^ (9 * t) := by rw [← pow_mul]
          have hdiv4 : 4096 / ε' ^ 4 = 4096 * (1 / ε') ^ 4 := by field_simp
          rw [hdiv4]
          calc 32 * (p : ℝ) * (256 * (288 : ℝ) ^ s) * (s : ℝ) *
                ((n : ℝ) / r₀) ^ ((s : ℝ) / 2) * (4096 * (1 / ε') ^ 4) * Real.exp 100
              ≤ 32 * (2 * (t : ℝ) * Real.log n) * (256 * (2 : ℝ) ^ (9 * t)) * (2 : ℝ) ^ t *
                  (n : ℝ) ^ ((s : ℝ) / 2) *
                  (4096 * ((2 : ℝ) ^ (4 * t + 8) * (n : ℝ) ^ (1 / (adaptiveDenom t : ℝ)) *
                    Real.log n) ^ 4) * (2 : ℝ) ^ (160 : ℕ) := by
                gcongr; exact exp_100_le_two_pow_160
            _ = (32 * 2 * 256 * 4096) * (t : ℝ) * (2 : ℝ) ^ (9 * t) * (2 : ℝ) ^ t *
                  ((2 : ℝ) ^ (4 * t + 8)) ^ 4 * (2 : ℝ) ^ (160 : ℕ) *
                  ((n : ℝ) ^ ((s : ℝ) / 2) * ((n : ℝ) ^ (1 / (adaptiveDenom t : ℝ))) ^ 4) *
                  (Real.log n) ^ 5 := by ring
            _ ≤ (2 : ℝ) ^ (26 : ℕ) * (2 : ℝ) ^ t * (2 : ℝ) ^ (9 * t) * (2 : ℝ) ^ t *
                  (2 : ℝ) ^ (16 * t + 32) * (2 : ℝ) ^ (160 : ℕ) *
                  (n : ℝ) ^ (adaptiveStretchExp t) * (Real.log n) ^ 5 := by
                  rw [hpow4, ← pow_mul, show (4 * t + 8) * 4 = 16 * t + 32 by ring]
                  gcongr; norm_num
            _ = (2 : ℝ) ^ (27 * t + 218) * (n : ℝ) ^ (adaptiveStretchExp t) * (Real.log n) ^ 5 := by
                  rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 3; ring
            _ ≤ (2 : ℝ) ^ (1000 * t + 500) * cRefute ^ t *
                  (n : ℝ) ^ (adaptiveStretchExp t) * (Real.log n) ^ 5 := by
                  have hpow : (2 : ℝ) ^ (27 * t + 218) ≤
                      (2 : ℝ) ^ (1000 * t + 500) * cRefute ^ t :=
                    (pow_le_pow_right₀ (by norm_num) (by omega)).trans
                      (le_mul_of_one_le_right (by positivity) hcR1)
                  gcongr
            _ ≤ m' := hm'_ge
        have hm_ratio : 32 * (p : ℝ) * (256 * (288 : ℝ) ^ s) * (s : ℝ) *
            ((n : ℝ) / r₀) ^ ((s : ℝ) / 2) * (4096 / ε' ^ 4) ≤ m' := by
          have he1 : (1 : ℝ) ≤ Real.exp 100 := Real.one_le_exp (by norm_num)
          exact (le_mul_of_one_le_right (by positivity) he1).trans hnum_odd
        obtain ⟨cert, hsound, hfail⟩ := oddKikuchi_refute_flexible hm' hs3 le_rfl (by omega)
          (by omega) hp_pos hε'_pos hε'_le1 hη hm_left hm_ratio (hD'_kw (4 * p)) ψ
        refine ⟨cert, hsound, ?_⟩
        have hch_mul : ((s - 1 : ℕ) : ℝ) * ((2 * n).choose r₀ : ℝ) ≤ (2 * (n : ℝ)) ^ t := by
          have hch : ((2 * n).choose r₀ : ℝ) ≤ (2 * (n : ℝ)) ^ r₀ := by
            simpa using choose_le_pow_real (2 * n) r₀
          have hs_le_2n : ((s - 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
            exact_mod_cast (show s - 1 ≤ 2 * n by omega)
          calc ((s - 1 : ℕ) : ℝ) * ((2 * n).choose r₀ : ℝ)
              ≤ (2 * (n : ℝ)) * (2 * (n : ℝ)) ^ r₀ :=
                mul_le_mul hs_le_2n hch (Nat.cast_nonneg _) (by positivity)
            _ = (2 * (n : ℝ)) ^ (r₀ + 1) := (pow_succ' _ _).symm
            _ ≤ (2 * (n : ℝ)) ^ t :=
                pow_le_pow_right₀ (by linarith only [hn_ge1]) (by dsimp only [r₀]; omega)
        have hrat : (32 * (p : ℝ) * (256 * (288 : ℝ) ^ s) * (s : ℝ) *
            ((n : ℝ) / r₀) ^ ((s : ℝ) / 2) * (4096 / ε' ^ 4)) / (m' : ℝ) ≤ Real.exp (-100) := by
          rw [Real.exp_neg, div_le_iff₀ hm'R, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos 100)]
          exact hnum_odd
        have ht1 : ((s - 1 : ℕ) : ℝ) * (((2 * n).choose r₀ : ℝ) *
            ((32 * (p : ℝ) * (256 * (288 : ℝ) ^ s) * (s : ℝ) *
              ((n : ℝ) / r₀) ^ ((s : ℝ) / 2) * (4096 / ε' ^ 4)) / (m' : ℝ)) ^ p) ≤
            1 / (8 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t * n) := by
          rw [← mul_assoc]
          calc (((s - 1 : ℕ) : ℝ) * ((2 * n).choose r₀ : ℝ)) * _
              ≤ (2 * (n : ℝ)) ^ t * (Real.exp (-100)) ^ p :=
                mul_le_mul hch_mul (pow_le_pow_left₀ (by positivity) hrat p)
                  (by positivity) (by positivity)
            _ ≤ 1 / (8 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t * n) := hdecay
        have ht2 : ((s - 1 : ℕ) : ℝ) * (η * ((2 * n).choose r₀ : ℝ) / (ε' ^ 2 / 64) ^ (2 * p)) ≤
            1 / (8 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t * n) := by
          have hrew : ((s - 1 : ℕ) : ℝ) * (η * ((2 * n).choose r₀ : ℝ) / (ε' ^ 2 / 64) ^ (2 * p)) =
              (((s - 1 : ℕ) : ℝ) * ((2 * n).choose r₀ : ℝ)) * η * (64 / ε' ^ 2) ^ (2 * p) := by
            rw [div_pow (ε' ^ 2) (64 : ℝ) (2 * p), div_pow (64 : ℝ) (ε' ^ 2) (2 * p)]
            field_simp
          rw [hrew]
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hch_mul hη)
            (by positivity)).trans hbias_all
        rw [mul_add] at hfail
        linarith only [hfail, ht1, ht2, hsum_half]

end Papers.arxiv_2507_22265
