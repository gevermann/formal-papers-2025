module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirza Ahad Baig, Krzysztof Pietrzak, "On
   the (in)security of Proofs-of-Space based Longest-Chain Blockchains", arXiv:2505.14891,
   https://arxiv.org/abs/2505.14891. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_14891.ForkingGame
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Impossibility Result for PoSpace Chain Selection Rules

Formalization of Theorem 1 (`thm:main`), Lemma 3 (`lem:Sprof1toSprof2`), and Lemma 4
(`lem:Sprof2toSprof1`) from Section 2.6 and Appendix A.1 of
Mirza Ahad Baig and Krzysztof Pietrzak, *On the (in)security of Proofs-of-Space based
Longest-Chain Blockchains* (`arXiv:2505.14891`).

## Main definitions

- `tentHalfWidth`, `flatLength`, `impossibilityForkLength`: the fork-length parameters
  `k = ⌈log φ / log (1 + ε)⌉₊`, `l`, and `ℓ = l + 2k` of Theorem 1.
- `chainS`, `chainSTilde`: the mirrored space profiles `S` and `S̃` (Appendix A.1).

## Main results

- `adversary_creates_profileSTilde_from_profileS`: Lemma 3 (`lem:Sprof1toSprof2`).
- `adversary_creates_profileS_from_profileSTilde`: Lemma 4 (`lem:Sprof2toSprof1`).
- `impossibility_result`: Theorem 1 (`thm:main`), showing every order-independent chain
  selection rule `Λ` can be `ℓ`-forked in `impossibilityForkLength φ ε ρ` steps.
-/

public section

namespace Papers.arxiv_2505_14891

/-! ### Fork-Length Parameters and Logarithmic Bounds -/

/-- Tent half-width `k = ⌈log φ / log (1 + ε)⌉₊` used in Theorems 1 and 2. -/
noncomputable def tentHalfWidth (φ ε : ℝ) : ℕ :=
  ⌈Real.log φ / Real.log (1 + ε)⌉₊

/-- Flat-section length `l` in Theorem 1 (`thm:main`, Appendix A.1):
`⌈ρ · φ² · (1 + ε) · ((1 + ε - 1 / φ) / ε)⌉₊ + ⌈ρ · φ² · ((1 + ε - 1 / φ) / ε)⌉₊`. -/
noncomputable def flatLength (φ ε : ℝ) (ρ : ℕ) : ℕ :=
  ⌈(ρ : ℝ) * φ ^ 2 * (1 + ε) * (((1 + ε) - 1 / φ) / ε)⌉₊ +
    ⌈(ρ : ℝ) * φ ^ 2 * (((1 + ε) - 1 / φ) / ε)⌉₊

/-- Total fork length `ℓ = l + 2k` of Theorem 1 (`thm:main`). -/
noncomputable def impossibilityForkLength (φ ε : ℝ) (ρ : ℕ) : ℕ :=
  flatLength φ ε ρ + 2 * tentHalfWidth φ ε

/-- For `φ > 1` and `ε > 0`, `tentHalfWidth φ ε ≥ 1`. -/
theorem tentHalfWidth_pos {φ ε : ℝ} (hφ : 1 < φ) (hε : 0 < ε) : 1 ≤ tentHalfWidth φ ε := by
  have hlogφ : 0 < Real.log φ := Real.log_pos hφ
  have hlogε : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  have hdiv : 0 < Real.log φ / Real.log (1 + ε) := div_pos hlogφ hlogε
  exact Nat.one_le_iff_ne_zero.mpr (by
    intro h
    have := Nat.ceil_eq_zero.mp h
    linarith)

/-- Lower bound `φ ≤ (1 + ε)^k` for `k = tentHalfWidth φ ε`. -/
theorem le_one_add_pow_tentHalfWidth {φ ε : ℝ} (hφ : 1 < φ) (hε : 0 < ε) :
    φ ≤ (1 + ε) ^ tentHalfWidth φ ε := by
  have h1e : 0 < 1 + ε := by linarith
  have hφpos : 0 < φ := by linarith
  have hlogε : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  have hceil : Real.log φ / Real.log (1 + ε) ≤ (tentHalfWidth φ ε : ℝ) := Nat.le_ceil _
  have hmul : Real.log φ ≤ (tentHalfWidth φ ε : ℝ) * Real.log (1 + ε) :=
    (div_le_iff₀ hlogε).mp hceil
  rw [← Real.log_pow] at hmul
  have hexp := Real.exp_le_exp.mpr hmul
  rwa [Real.exp_log hφpos, Real.exp_log (pow_pos h1e _)] at hexp

/-- Strict sub-peak bound `(1 + ε)^{k - 1} < φ` for `k = tentHalfWidth φ ε`. -/
theorem one_add_pow_tentHalfWidth_sub_one_lt {φ ε : ℝ} (hφ : 1 < φ) (hε : 0 < ε) :
    (1 + ε) ^ (tentHalfWidth φ ε - 1) < φ := by
  have hk1 : 1 ≤ tentHalfWidth φ ε := tentHalfWidth_pos hφ hε
  have h1e : 0 < 1 + ε := by linarith
  have hφpos : 0 < φ := by linarith
  have hlogε : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  have hlt_nat : tentHalfWidth φ ε - 1 < tentHalfWidth φ ε := by omega
  have hlt_real : ((tentHalfWidth φ ε - 1 : ℕ) : ℝ) < Real.log φ / Real.log (1 + ε) :=
    Nat.lt_ceil.mp hlt_nat
  have hmul : ((tentHalfWidth φ ε - 1 : ℕ) : ℝ) * Real.log (1 + ε) < Real.log φ :=
    (lt_div_iff₀ hlogε).mp hlt_real
  rw [← Real.log_pow] at hmul
  have hexp := Real.exp_lt_exp.mpr hmul
  rwa [Real.exp_log (pow_pos h1e _), Real.exp_log hφpos] at hexp

/-- Upper peak bound `(1 + ε)^k < φ * (1 + ε)` for `k = tentHalfWidth φ ε`. -/
theorem one_add_pow_tentHalfWidth_lt {φ ε : ℝ} (hφ : 1 < φ) (hε : 0 < ε) :
    (1 + ε) ^ tentHalfWidth φ ε < φ * (1 + ε) := by
  have hk1 : 1 ≤ tentHalfWidth φ ε := tentHalfWidth_pos hφ hε
  have h1e : 0 < 1 + ε := by linarith
  have hsub := one_add_pow_tentHalfWidth_sub_one_lt hφ hε
  have hpow : (1 + ε) ^ tentHalfWidth φ ε = (1 + ε) ^ (tentHalfWidth φ ε - 1) * (1 + ε) := by
    conv_lhs => rw [show tentHalfWidth φ ε = (tentHalfWidth φ ε - 1) + 1 by omega, pow_succ]
  rw [hpow]
  exact mul_lt_mul_of_pos_right hsub h1e

/-- Upper bound on `tentHalfWidth`: if `φ ≤ (1 + ε)^n` (with `φ > 0, ε > 0`), then
`tentHalfWidth φ ε ≤ n`. -/
theorem tentHalfWidth_le_of_le_pow {φ ε : ℝ} {n : ℕ} (hφ : 0 < φ) (hε : 0 < ε)
    (h : φ ≤ (1 + ε) ^ n) : tentHalfWidth φ ε ≤ n := by
  unfold tentHalfWidth
  rw [Nat.ceil_le]
  have hlog_pos : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  rw [div_le_iff₀ hlog_pos, ← Real.log_pow]
  exact Real.log_le_log hφ h

/-- For `φ > 1`, `ε > 0`, `ρ ≥ 1`, `flatLength φ ε ρ ≥ 1`. -/
theorem flatLength_pos {φ ε : ℝ} {ρ : ℕ} (hφ : 1 < φ) (hε : 0 < ε) (hρ : 1 ≤ ρ) :
    1 ≤ flatLength φ ε ρ := by
  have hφpos : 0 < φ := by linarith
  have hinv_lt : 1 / φ < 1 := (div_lt_one hφpos).mpr hφ
  have hnum : 0 < (1 + ε) - 1 / φ := by linarith
  have hρpos : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast (by omega : 0 < ρ)
  have hterm : 0 < (ρ : ℝ) * φ ^ 2 * (((1 + ε) - 1 / φ) / ε) := by positivity
  have h2 : 1 ≤ ⌈(ρ : ℝ) * φ ^ 2 * (((1 + ε) - 1 / φ) / ε)⌉₊ :=
    Nat.one_le_iff_ne_zero.mpr (by
      intro h
      have := Nat.ceil_eq_zero.mp h
      linarith)
  unfold flatLength
  omega

/-- Closed form for `∑_{i=0}^{n-1} (1 + ε)^i = ((1 + ε)^n - 1) / ε`. -/
theorem geom_sum_one_add {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∑ i ∈ Finset.range n, (1 + ε) ^ i = ((1 + ε) ^ n - 1) / ε := by
  have hε_ne : ε ≠ 0 := ne_of_gt hε
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    field_simp [hε_ne]
    ring

/-! ### Space Profiles `S` and `S̃` (Appendix A.1) -/

/-- Rising tent blocks with spaces `(1 + ε)^1, ..., (1 + ε)^k`. -/
def tentUpBlocks (ε : ℝ) (hε : 0 < ε) (k : ℕ) : List Block :=
  (List.range k).map fun i => ⟨(1 + ε) ^ (i + 1), pow_pos (by linarith) _, 0⟩

/-- Falling tent blocks with spaces `(1 + ε)^{k-1}, ..., (1 + ε)^0 = 1`. -/
def tentDownBlocks (ε : ℝ) (hε : 0 < ε) (k : ℕ) : List Block :=
  (List.range k).map fun i => ⟨(1 + ε) ^ (k - 1 - i), pow_pos (by linarith) _, 0⟩

/-- Full `2k`-block tent segment `tentUpBlocks ++ tentDownBlocks`. -/
def tentBlocks (ε : ℝ) (hε : 0 < ε) (k : ℕ) : List Block :=
  tentUpBlocks ε hε k ++ tentDownBlocks ε hε k

/-- Flat `l`-block segment where every block has space `1`. -/
def flatBlocks (l : ℕ) : List Block :=
  List.replicate l ⟨1, zero_lt_one, 0⟩

/-- First chain `C_0^ℓ` with space profile `S`: tent on `[1, 2k]`, then flat `1` on
`[2k + 1, 2k + l]`. -/
noncomputable def chainS (φ ε : ℝ) (hε : 0 < ε) (ρ : ℕ) : Chain :=
  ⟨tentBlocks ε hε (tentHalfWidth φ ε) ++ flatBlocks (flatLength φ ε ρ)⟩

/-- Second chain `C̃_0^ℓ` with space profile `S̃`: flat `1` on `[1, l]`, then tent on
`[l + 1, l + 2k]`. -/
noncomputable def chainSTilde (φ ε : ℝ) (hε : 0 < ε) (ρ : ℕ) : Chain :=
  ⟨flatBlocks (flatLength φ ε ρ) ++ tentBlocks ε hε (tentHalfWidth φ ε)⟩

/-- Length of `chainS` equals `impossibilityForkLength φ ε ρ`. -/
theorem length_chainS (φ ε : ℝ) (hε : 0 < ε) (ρ : ℕ) :
    (chainS φ ε hε ρ).length = impossibilityForkLength φ ε ρ := by
  simp only [chainS, Chain.length_mk, tentBlocks, tentUpBlocks, tentDownBlocks, flatBlocks,
    impossibilityForkLength, List.length_append, List.length_map, List.length_range,
    List.length_replicate]
  omega

/-- Length of `chainSTilde` equals `impossibilityForkLength φ ε ρ`. -/
theorem length_chainSTilde (φ ε : ℝ) (hε : 0 < ε) (ρ : ℕ) :
    (chainSTilde φ ε hε ρ).length = impossibilityForkLength φ ε ρ := by
  simp only [chainSTilde, Chain.length_mk, tentBlocks, tentUpBlocks, tentDownBlocks, flatBlocks,
    impossibilityForkLength, List.length_append, List.length_map, List.length_range,
    List.length_replicate]
  omega

/-- `chainS` and `chainSTilde` diverge immediately at the first post-genesis block (`λ = 0`). -/
theorem commonPrefixLen_chainS_chainSTilde {φ ε : ℝ} {ρ : ℕ} (hφ : 1 < φ) (hε : 0 < ε)
    (hρ : 1 ≤ ρ) :
    (chainS φ ε hε ρ).commonPrefixLen (chainSTilde φ ε hε ρ) = 0 := by
  have hk1 : 1 ≤ tentHalfWidth φ ε := tentHalfWidth_pos hφ hε
  have hl1 : 1 ≤ flatLength φ ε ρ := flatLength_pos hφ hε hρ
  obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : tentHalfWidth φ ε ≠ 0)
  obtain ⟨l', hl'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : flatLength φ ε ρ ≠ 0)
  have h1 : (chainS φ ε hε ρ).blocks =
      ⟨(1 + ε) ^ 1, pow_pos (by linarith) 1, 0⟩ ::
        (((List.range k').map (fun i =>
            ⟨(1 + ε) ^ (i + 2), pow_pos (by linarith) _, 0⟩)) ++
          tentDownBlocks ε hε (tentHalfWidth φ ε) ++ flatBlocks (flatLength φ ε ρ)) := by
    have hup : tentUpBlocks ε hε (tentHalfWidth φ ε) =
        ⟨(1 + ε) ^ 1, pow_pos (by linarith) 1, 0⟩ ::
          (List.range k').map (fun i => ⟨(1 + ε) ^ (i + 2), pow_pos (by linarith) _, 0⟩) := by
      unfold tentUpBlocks
      rw [hk', List.range_succ_eq_map, List.map_cons, List.map_map]
      rfl
    simp only [chainS, tentBlocks, hup, List.cons_append, List.append_assoc]
  have h2 : (chainSTilde φ ε hε ρ).blocks =
      ⟨1, zero_lt_one, 0⟩ ::
        (List.replicate l' ⟨1, zero_lt_one, 0⟩ ++ tentBlocks ε hε (tentHalfWidth φ ε)) := by
    simp only [chainSTilde, flatBlocks, hl', List.replicate_succ, List.cons_append]
  have hne : (⟨(1 + ε) ^ 1, pow_pos (by linarith) 1, 0⟩ : Block) ≠ ⟨1, zero_lt_one, 0⟩ := by
    intro h
    have hs := congrArg Block.space h
    simp only [pow_one] at hs
    linarith
  exact Chain.commonPrefixLen_eq_zero_of_cons_ne h1 h2 hne

/-- `chainS` and `chainSTilde` are distinct chains. -/
theorem chainS_ne_chainSTilde {φ ε : ℝ} {ρ : ℕ} (hφ : 1 < φ) (hε : 0 < ε) (hρ : 1 ≤ ρ) :
    chainS φ ε hε ρ ≠ chainSTilde φ ε hε ρ := by
  intro h
  have hcp := commonPrefixLen_chainS_chainSTilde hφ hε hρ (ρ := ρ)
  rw [h, Chain.commonPrefixLen_self, length_chainSTilde] at hcp
  have hl1 := flatLength_pos hφ hε hρ
  unfold impossibilityForkLength at hcp
  omega

/-! ### Replot Budget Bound for Constructing the Tent (Appendix A.1) -/

/-- Pair each tent block `b` with its replot count `⌈b.space * φ - 1⌉₊`. -/
noncomputable def tentBuildList (φ ε : ℝ) (hε : 0 < ε) (k : ℕ) : List (Block × ℕ) :=
  (tentBlocks ε hε k).map fun b => (b, ⌈b.space * φ - 1⌉₊)

private theorem list_sum_map_range_real (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, Finset.sum_range_succ, ih]

private theorem list_sum_map_range_nat (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, Finset.sum_range_succ, ih]

/-- Every block in `tentBlocks` has space at least `1`. -/
private theorem one_le_space_of_mem_tentBlocks {ε : ℝ} (hε : 0 < ε) {k : ℕ} {b : Block}
    (hb : b ∈ tentBlocks ε hε k) : 1 ≤ b.space := by
  simp only [tentBlocks, List.mem_append, tentUpBlocks, tentDownBlocks, List.mem_map] at hb
  rcases hb with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
  · exact one_le_pow₀ (by linarith)
  · exact one_le_pow₀ (by linarith)

/-- Core arithmetic inequality of Appendix A.1 (`para:replottent`):
the total rounds required to replot all `2k` blocks of the tent using adversarial space `1 / φ`
is at most `flatLength φ ε ρ`. -/
theorem tent_replot_rounds_le_flatLength {φ ε : ℝ} {ρ : ℕ} (hφ : 1 < φ) (hε : 0 < ε) :
    ((tentBuildList φ ε hε (tentHalfWidth φ ε)).map Prod.snd).sum * ρ ≤ flatLength φ ε ρ := by
  let k := tentHalfWidth φ ε
  have h1e : 0 < 1 + ε := by linarith
  have hφpos : 0 < φ := by linarith
  have hup_le :
      (((tentUpBlocks ε hε k).map fun b => ⌈b.space * φ - 1⌉₊).sum : ℝ) ≤
        ∑ i ∈ Finset.range k, (1 + ε) ^ (i + 1) * φ := by
    simp only [tentUpBlocks, List.map_map, Function.comp_def, list_sum_map_range_nat, Nat.cast_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hpow1 : 1 ≤ (1 + ε) ^ (i + 1) := one_le_pow₀ (by linarith)
    have hnn : 0 ≤ (1 + ε) ^ (i + 1) * φ - 1 := by nlinarith
    have hlt := Nat.ceil_lt_add_one hnn
    linarith
  have hdown_le :
      (((tentDownBlocks ε hε k).map fun b => ⌈b.space * φ - 1⌉₊).sum : ℝ) ≤
        ∑ i ∈ Finset.range k, (1 + ε) ^ i * φ := by
    simp only [tentDownBlocks, List.map_map, Function.comp_def, list_sum_map_range_nat,
      Nat.cast_sum]
    have href :
        ∑ i ∈ Finset.range k, ((⌈(1 + ε) ^ (k - 1 - i) * φ - 1⌉₊ : ℕ) : ℝ) =
          ∑ i ∈ Finset.range k, ((⌈(1 + ε) ^ i * φ - 1⌉₊ : ℕ) : ℝ) :=
      Finset.sum_range_reflect (fun i => ((⌈(1 + ε) ^ i * φ - 1⌉₊ : ℕ) : ℝ)) k
    rw [href]
    refine Finset.sum_le_sum fun i _ => ?_
    have hpow1 : 1 ≤ (1 + ε) ^ i := one_le_pow₀ (by linarith)
    have hnn : 0 ≤ (1 + ε) ^ i * φ - 1 := by nlinarith
    have hlt := Nat.ceil_lt_add_one hnn
    linarith
  have hsum_split :
      ((tentBuildList φ ε hε k).map Prod.snd).sum =
        ((tentUpBlocks ε hε k).map fun b => ⌈b.space * φ - 1⌉₊).sum +
          ((tentDownBlocks ε hε k).map fun b => ⌈b.space * φ - 1⌉₊).sum := by
    simp [tentBuildList, tentBlocks, List.map_append, List.sum_append, List.map_map,
      Function.comp_def]
  have hpeak : (1 + ε) ^ k ≤ φ * (1 + ε) := le_of_lt (one_add_pow_tentHalfWidth_lt hφ hε)
  have hsum_down :
      ∑ i ∈ Finset.range k, (1 + ε) ^ i * φ = φ * (((1 + ε) ^ k - 1) / ε) := by
    rw [← Finset.sum_mul, geom_sum_one_add hε k, mul_comm]
  have hsum_up :
      ∑ i ∈ Finset.range k, (1 + ε) ^ (i + 1) * φ = φ * (1 + ε) * (((1 + ε) ^ k - 1) / ε) := by
    have hfactor : ∀ i ∈ Finset.range k,
        (1 + ε) ^ (i + 1) * φ = ((1 + ε) ^ i) * (φ * (1 + ε)) := fun i _ => by
      rw [pow_succ]; ring
    rw [Finset.sum_congr rfl hfactor, ← Finset.sum_mul, geom_sum_one_add hε k, mul_comm]
  have hfrac_le : ((1 + ε) ^ k - 1) / ε ≤ (φ * (1 + ε) - 1) / ε :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt hε)
  have hterm1 :
      (ρ : ℝ) * (∑ i ∈ Finset.range k, (1 + ε) ^ (i + 1) * φ) ≤
        (ρ : ℝ) * φ ^ 2 * (1 + ε) * (((1 + ε) - 1 / φ) / ε) := by
    rw [hsum_up]
    have h1 : (ρ : ℝ) * (φ * (1 + ε) * (((1 + ε) ^ k - 1) / ε)) ≤
        (ρ : ℝ) * (φ * (1 + ε) * ((φ * (1 + ε) - 1) / ε)) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg ρ)
      exact mul_le_mul_of_nonneg_left hfrac_le (by positivity)
    have h2 : (ρ : ℝ) * (φ * (1 + ε) * ((φ * (1 + ε) - 1) / ε)) =
        (ρ : ℝ) * φ ^ 2 * (1 + ε) * (((1 + ε) - 1 / φ) / ε) := by
      field_simp [ne_of_gt hφpos, ne_of_gt hε]
    linarith
  have hterm2 :
      (ρ : ℝ) * (∑ i ∈ Finset.range k, (1 + ε) ^ i * φ) ≤
        (ρ : ℝ) * φ ^ 2 * (((1 + ε) - 1 / φ) / ε) := by
    rw [hsum_down]
    have h1 : (ρ : ℝ) * (φ * (((1 + ε) ^ k - 1) / ε)) ≤
        (ρ : ℝ) * (φ * ((φ * (1 + ε) - 1) / ε)) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg ρ)
      exact mul_le_mul_of_nonneg_left hfrac_le (le_of_lt hφpos)
    have h2 : (ρ : ℝ) * (φ * ((φ * (1 + ε) - 1) / ε)) =
        (ρ : ℝ) * φ ^ 2 * (((1 + ε) - 1 / φ) / ε) := by
      field_simp [ne_of_gt hφpos, ne_of_gt hε]
    linarith
  have hreal_bound :
      ((((tentBuildList φ ε hε k).map Prod.snd).sum * ρ : ℕ) : ℝ) ≤ (flatLength φ ε ρ : ℝ) := by
    rw [hsum_split, Nat.cast_mul, Nat.cast_add]
    have hcomb :
        ((((tentUpBlocks ε hε k).map fun b => ⌈b.space * φ - 1⌉₊).sum : ℝ) +
            (((tentDownBlocks ε hε k).map fun b => ⌈b.space * φ - 1⌉₊).sum : ℝ)) * (ρ : ℝ) ≤
          (ρ : ℝ) * (∑ i ∈ Finset.range k, (1 + ε) ^ (i + 1) * φ) +
            (ρ : ℝ) * (∑ i ∈ Finset.range k, (1 + ε) ^ i * φ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) ρ]
    have hceil1 : (ρ : ℝ) * φ ^ 2 * (1 + ε) * (((1 + ε) - 1 / φ) / ε) ≤
        (⌈(ρ : ℝ) * φ ^ 2 * (1 + ε) * (((1 + ε) - 1 / φ) / ε)⌉₊ : ℝ) := Nat.le_ceil _
    have hceil2 : (ρ : ℝ) * φ ^ 2 * (((1 + ε) - 1 / φ) / ε) ≤
        (⌈(ρ : ℝ) * φ ^ 2 * (((1 + ε) - 1 / φ) / ε)⌉₊ : ℝ) := Nat.le_ceil _
    unfold flatLength
    rw [Nat.cast_add]
    linarith
  exact_mod_cast hreal_bound

/-! ### Helper for Constant-Factor Ramp Steps -/

/-- Advance `n` unlocked idle rounds with constant multiplier `γ ∈ [(1 + ε)⁻¹, 1 + ε]`. -/
private theorem reach_mul_idle {φ ε : ℝ} {ρ : ℕ} (hφ : 1 < φ) (hε : 0 < ε)
    (γ : ℝ) (hγ_lo : (1 + ε)⁻¹ ≤ γ) (hγ_hi : γ ≤ 1 + ε) (n : ℕ)
    {st : GameState} (hr : Reachable φ ε ρ st) (hlock : st.lock = 0)
    (hfork : n = 0 → st.forking = true) :
    Reachable φ ε ρ
      { round := st.round + n
        lock := 0
        advSpace := st.advSpace * γ ^ n
        advSpace_pos := mul_pos st.advSpace_pos (pow_pos (gamma_pos_of_inv_le hε hγ_lo) n)
        honestChain := ⟨st.honestChain.blocks ++
          (List.range n).map (fun t =>
            ⟨st.advSpace * γ ^ (t + 1) * φ,
              mul_pos (mul_pos st.advSpace_pos
                (pow_pos (gamma_pos_of_inv_le hε hγ_lo) (t + 1))) (by linarith), 0⟩)⟩
        forkBase := st.forkBase
        advSuffix := st.advSuffix
        forking := true } := by
  have hγ := gamma_pos_of_inv_le hε hγ_lo
  induction n with
  | zero =>
    have hf := hfork rfl
    have heq :
        ({ round := st.round + 0
           lock := 0
           advSpace := st.advSpace * γ ^ 0
           advSpace_pos := mul_pos st.advSpace_pos (pow_pos hγ 0)
           honestChain := ⟨st.honestChain.blocks ++
             (List.range 0).map (fun t =>
               ⟨st.advSpace * γ ^ (t + 1) * φ,
                 mul_pos (mul_pos st.advSpace_pos (pow_pos hγ (t + 1))) (by linarith), 0⟩)⟩
           forkBase := st.forkBase
           advSuffix := st.advSuffix
           forking := true } : GameState) = st := by
      cases st
      simp_all
    rw [heq]
    exact hr
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      have hst := GameStep.bootstrap (ρ := ρ) hφ hε γ hγ_lo hγ_hi hlock [] (by simp)
      have hr' := Reachable.step hr hst
      convert hr' using 1
      refine GameState.ext (by simp) rfl (by simp) ?_ rfl (by simp) rfl
      apply Chain.ext
      simp [advanceHonest_blocks]
    · have ih' := ih (fun h => False.elim (hm h))
      let stMid : GameState :=
        { round := st.round + m
          lock := 0
          advSpace := st.advSpace * γ ^ m
          advSpace_pos := mul_pos st.advSpace_pos (pow_pos hγ m)
          honestChain := ⟨st.honestChain.blocks ++
            (List.range m).map (fun t =>
              ⟨st.advSpace * γ ^ (t + 1) * φ,
                mul_pos (mul_pos st.advSpace_pos (pow_pos hγ (t + 1))) (by linarith), 0⟩)⟩
          forkBase := st.forkBase
          advSuffix := st.advSuffix
          forking := true }
      have hst := GameStep.bootstrap (st := stMid) (ρ := ρ) hφ hε γ hγ_lo hγ_hi rfl [] (by simp)
      have hr' := Reachable.step ih' hst
      convert hr' using 1
      refine GameState.ext (by simp [stMid]; omega) rfl ?_ ?_ (by simp [stMid])
        (by simp [stMid]) rfl
      · simp only [stMid, pow_succ]; ring
      · apply Chain.ext
        simp only [stMid, advanceHonest_blocks, List.range_succ, List.map_append,
          List.map_singleton, List.append_assoc]
        congr 3
        apply Block.ext
        · simp only [pow_succ]; ring
        · rfl

/-- Helper: execute a `k`-step rising ramp followed by bootstrapping `boot` at the peak round `k`,
and then a `k`-step falling ramp back to space `1 / φ`, starting from `advSpace = 1 / φ`. -/
private theorem reach_tent_honest_with_peak_bootstrap {φ ε : ℝ} {ρ : ℕ} (hφ : 1 < φ) (hε : 0 < ε)
    {st : GameState} (hr : Reachable φ ε ρ st) (hlock : st.lock = 0)
    (hsA : st.advSpace = 1 / φ) (boot : List Block) (hboot : ∀ b ∈ boot, b.space ≤ 1) :
    let k := tentHalfWidth φ ε
    Reachable φ ε ρ
      { round := st.round + 2 * k
        lock := 0
        advSpace := 1 / φ
        advSpace_pos := div_pos zero_lt_one (by linarith)
        honestChain := ⟨st.honestChain.blocks ++ tentBlocks ε hε k⟩
        forkBase := st.forkBase
        advSuffix := st.advSuffix ++ boot
        forking := true } := by
  intro k
  have hk1 : 1 ≤ k := tentHalfWidth_pos hφ hε
  have h1e : 0 < 1 + ε := by linarith
  have hφpos : 0 < φ := by linarith
  have hsA0 : 0 < (1 : ℝ) / φ := div_pos zero_lt_one hφpos
  have hup_lo : (1 + ε)⁻¹ ≤ 1 + ε :=
    le_trans (inv_le_one_of_one_le₀ (by linarith)) (by linarith)
  have hdn_hi : (1 + ε)⁻¹ ≤ 1 + ε := hup_lo
  -- Step A: `k - 1` rising idle rounds (`γ = 1 + ε`), reaching `advSpace = (1/φ) * (1+ε)^(k-1)`.
  have hreach1 :
      Reachable φ ε ρ
        { round := st.round + (k - 1)
          lock := 0
          advSpace := (1 / φ) * (1 + ε) ^ (k - 1)
          advSpace_pos := mul_pos hsA0 (pow_pos h1e (k - 1))
          honestChain := ⟨st.honestChain.blocks ++
            (List.range (k - 1)).map (fun t =>
              ⟨(1 + ε) ^ (t + 1), pow_pos h1e _, 0⟩)⟩
          forkBase := st.forkBase
          advSuffix := st.advSuffix
          forking := if k - 1 = 0 then st.forking else true } := by
    by_cases hk1_eq : k - 1 = 0
    · simp only [hk1_eq, ↓reduceIte, add_zero, pow_zero, mul_one, List.range_zero, List.map_nil,
        List.append_nil]
      convert hr using 1
      exact GameState.ext rfl hlock.symm hsA.symm rfl rfl rfl rfl
    · simp only [hk1_eq, ↓reduceIte]
      have hr_raw := reach_mul_idle hφ hε (1 + ε) hup_lo le_rfl (k - 1) hr hlock
        (fun h => False.elim (hk1_eq h))
      convert hr_raw using 1
      refine GameState.ext rfl rfl (by simp [hsA]) ?_ rfl rfl rfl
      apply Chain.ext
      dsimp only
      congr 1
      refine List.map_congr_left fun t _ => ?_
      apply Block.ext
      · dsimp only
        rw [hsA]
        field_simp [ne_of_gt hφpos]
      · rfl
  -- Step B: Peak round `k` (`γ = 1 + ε`), where `advSpace = (1/φ)*(1+ε)^k ≥ 1`, bootstrap `boot`.
  let st1 : GameState :=
    { round := st.round + (k - 1)
      lock := 0
      advSpace := (1 / φ) * (1 + ε) ^ (k - 1)
      advSpace_pos := mul_pos hsA0 (pow_pos h1e (k - 1))
      honestChain := ⟨st.honestChain.blocks ++
        (List.range (k - 1)).map (fun t =>
          ⟨(1 + ε) ^ (t + 1), pow_pos h1e _, 0⟩)⟩
      forkBase := st.forkBase
      advSuffix := st.advSuffix
      forking := if k - 1 = 0 then st.forking else true }
  have hpeak_adv : 1 ≤ (1 / φ) * (1 + ε) ^ (k - 1) * (1 + ε) := by
    have hpow : (1 + ε) ^ (k - 1) * (1 + ε) = (1 + ε) ^ k := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    rw [mul_assoc, hpow, one_div_mul_eq_div, one_le_div hφpos]
    exact le_one_add_pow_tentHalfWidth hφ hε
  have hst2 := GameStep.bootstrap (st := st1) (ρ := ρ) hφ hε (1 + ε) hup_lo le_rfl rfl boot
    (fun b hb => le_trans (hboot b hb) hpeak_adv)
  have hr2_raw := Reachable.step hreach1 hst2
  let st2 : GameState :=
    { round := st.round + k
      lock := 0
      advSpace := (1 / φ) * (1 + ε) ^ k
      advSpace_pos := mul_pos hsA0 (pow_pos h1e k)
      honestChain := ⟨st.honestChain.blocks ++ tentUpBlocks ε hε k⟩
      forkBase := st.forkBase
      advSuffix := st.advSuffix ++ boot
      forking := true }
  have hr2 : Reachable φ ε ρ st2 := by
    convert hr2_raw using 1
    refine GameState.ext (by simp [st2, st1]; omega) rfl ?_ ?_ rfl rfl rfl
    · simp only [st2, st1, mul_assoc]
      congr 1
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    · apply Chain.ext
      simp only [st2, st1, advanceHonest_blocks, List.append_assoc]
      congr 1
      have hup_eq : tentUpBlocks ε hε k =
          (List.range (k - 1)).map (fun t => ⟨(1 + ε) ^ (t + 1), pow_pos h1e _, 0⟩) ++
            [⟨(1 + ε) ^ k, pow_pos h1e k, 0⟩] := by
        unfold tentUpBlocks
        conv_lhs => rw [show k = (k - 1) + 1 by omega, List.range_succ, List.map_append,
          List.map_singleton]
        congr 2
        apply Block.ext
        · dsimp only; congr 1; omega
        · rfl
      rw [hup_eq]
      congr 2
      apply Block.ext
      · dsimp only
        have hpow : (1 + ε) ^ (k - 1) * (1 + ε) = (1 + ε) ^ k := by
          conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        calc
          (1 + ε) ^ k = (1 / φ) * ((1 + ε) ^ k) * φ := by field_simp [ne_of_gt hφpos]
          _ = (1 / φ) * ((1 + ε) ^ (k - 1) * (1 + ε)) * φ := by rw [hpow]
          _ = (1 / φ) * (1 + ε) ^ (k - 1) * (1 + ε) * φ := by ring
      · rfl
  -- Step C: `k` falling idle rounds (`γ = (1 + ε)⁻¹`), returning `advSpace` to `1 / φ`.
  have hr3_raw := reach_mul_idle hφ hε (1 + ε)⁻¹ le_rfl hdn_hi k hr2 rfl (fun _ => rfl)
  convert hr3_raw using 1
  refine GameState.ext (by simp [st2]; omega) rfl ?_ ?_ rfl rfl rfl
  · simp only [st2, mul_assoc]
    rw [inv_pow, mul_inv_cancel₀ (ne_of_gt (pow_pos h1e k)), mul_one]
  · apply Chain.ext
    simp only [st2, tentBlocks, List.append_assoc]
    congr 2
    unfold tentDownBlocks
    refine List.map_congr_left fun t ht => ?_
    have htk : t < k := List.mem_range.mp ht
    apply Block.ext
    · dsimp only
      have hpow : (1 + ε) ^ k = (1 + ε) ^ (k - 1 - t) * (1 + ε) ^ (t + 1) := by
        rw [← pow_add]
        congr 1
        omega
      rw [inv_pow, hpow]
      have hpos1 : (1 + ε) ^ (t + 1) ≠ 0 := ne_of_gt (pow_pos h1e _)
      field_simp [ne_of_gt hφpos, hpos1]
    · rfl

/-! ### Lemma 3 (`lem:Sprof1toSprof2`) and Lemma 4 (`lem:Sprof2toSprof1`) -/

/-- Lemma 3 (`lem:Sprof1toSprof2`, Appendix A.1): in the `(φ, ε, ρ)`-forking game, an adversary
can reach round `ℓ = l + 2k` with `lock = 0`, `forkBase = 0`, honest chain `chainS`, and
adversarial chain `chainSTilde`. -/
theorem adversary_creates_profileSTilde_from_profileS {φ ε : ℝ} {ρ : ℕ}
    (hφ : 1 < φ) (hε : 0 < ε) (hρ : 1 ≤ ρ) :
    ∃ st : GameState,
      Reachable φ ε ρ st ∧
      st.round = impossibilityForkLength φ ε ρ ∧
      st.forking = true ∧
      st.lock = 0 ∧
      st.forkBase = 0 ∧
      st.honestChain = chainS φ ε hε ρ ∧
      st.advChain = chainSTilde φ ε hε ρ := by
  let k := tentHalfWidth φ ε
  let l := flatLength φ ε ρ
  have hk1 : 1 ≤ k := tentHalfWidth_pos hφ hε
  have hl1 : 1 ≤ l := flatLength_pos hφ hε hρ
  have hφpos : 0 < φ := by linarith
  have hsA0 : 0 < (1 : ℝ) / φ := div_pos zero_lt_one hφpos
  have hr0 := Reachable.init (φ := φ) (ε := ε) (ρ := ρ) (1 / φ) hsA0
  -- Phase 1 (rounds `1 .. 2k`): honest builds tent; adversary bootstraps `flatBlocks l` at peak.
  have hr1_raw := reach_tent_honest_with_peak_bootstrap hφ hε hr0 (GameState.init_lock _ _)
    (GameState.init_advSpace _ _) (flatBlocks l) (fun b hb => by
      rcases List.mem_replicate.mp hb with ⟨_, rfl⟩
      exact le_rfl)
  let st1 : GameState :=
    { round := 2 * k
      lock := 0
      advSpace := 1 / φ
      advSpace_pos := hsA0
      honestChain := ⟨tentBlocks ε hε k⟩
      forkBase := 0
      advSuffix := flatBlocks l
      forking := true }
  have hr1 : Reachable φ ε ρ st1 := by
    convert hr1_raw using 1
    refine GameState.ext (by simp [st1, k]) rfl rfl ?_ (by simp [st1]) (by simp [st1]) rfl
    apply Chain.ext
    simp [st1, k]
  -- Phase 2 (rounds `2k + 1 .. 2k + R`): adversary builds `tentBlocks` by replotting (`R ≤ l`).
  let bs := tentBuildList φ ε hε k
  have hbs_pos : ∀ p ∈ bs, 1 ≤ p.2 := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨b, hb, rfl⟩
    have hb1 := one_le_space_of_mem_tentBlocks hε hb
    have hgt : 0 < b.space * φ - 1 := by nlinarith
    exact Nat.one_le_iff_ne_zero.mpr (by
      intro h
      have := Nat.ceil_eq_zero.mp h
      linarith)
  have hbs_bound : ∀ p ∈ bs, p.1.space ≤ (1 + (p.2 : ℝ)) * st1.advSpace := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨b, _, rfl⟩
    simp only [st1]
    have hceil : b.space * φ - 1 ≤ (⌈b.space * φ - 1⌉₊ : ℝ) := Nat.le_ceil _
    rw [mul_one_div, le_div_iff₀ hφpos]
    linarith
  have hbs_fst : bs.map Prod.fst = tentBlocks ε hε k := by
    simp [bs, tentBuildList, List.map_map, Function.comp_def]
  have hR_le : (bs.map Prod.snd).sum * ρ ≤ l := tent_replot_rounds_le_flatLength hφ hε
  have hr2 := reach_build_blocks_by_replot hφ hε hρ bs hbs_pos hr1 rfl (fun _ => rfl) hbs_bound
  -- Phase 3 (rounds `2k + R + 1 .. 2k + l`): adversary idles for `l - R` rounds.
  have hr3 := reach_const_idle hφ hε (l - (bs.map Prod.snd).sum * ρ) hr2 rfl (fun _ => rfl)
  let stEnd : GameState :=
    { round := l + 2 * k
      lock := 0
      advSpace := 1 / φ
      advSpace_pos := hsA0
      honestChain := chainS φ ε hε ρ
      forkBase := 0
      advSuffix := flatBlocks l ++ tentBlocks ε hε k
      forking := true }
  have hreach_end : Reachable φ ε ρ stEnd := by
    convert hr3 using 1
    refine GameState.ext (by simp [stEnd, st1]; omega) rfl rfl ?_ rfl
      (by simp [stEnd, st1, hbs_fst]) rfl
    apply Chain.ext
    simp only [stEnd, st1, chainS, flatBlocks, List.append_assoc]
    congr 1
    have hblk_eq : (⟨(1 / φ) * φ, mul_pos hsA0 hφpos, 0⟩ : Block) = ⟨1, zero_lt_one, 0⟩ := by
      apply Block.ext
      · field_simp [ne_of_gt hφpos]
      · rfl
    rw [hblk_eq, ← List.replicate_add]
    congr 1
    omega
  refine ⟨stEnd, hreach_end, rfl, rfl, rfl, rfl, rfl, ?_⟩
  apply Chain.ext
  simp [GameState.advChain_blocks, stEnd, chainSTilde, k, l]

/-- Lemma 4 (`lem:Sprof2toSprof1`, Appendix A.1): in the `(φ, ε, ρ)`-forking game, an adversary
can reach round `ℓ = l + 2k` with `lock = 0`, `forkBase = 0`, honest chain `chainSTilde`, and
adversarial chain `chainS`. -/
theorem adversary_creates_profileS_from_profileSTilde {φ ε : ℝ} {ρ : ℕ}
    (hφ : 1 < φ) (hε : 0 < ε) (hρ : 1 ≤ ρ) :
    ∃ st : GameState,
      Reachable φ ε ρ st ∧
      st.round = impossibilityForkLength φ ε ρ ∧
      st.forking = true ∧
      st.lock = 0 ∧
      st.forkBase = 0 ∧
      st.honestChain = chainSTilde φ ε hε ρ ∧
      st.advChain = chainS φ ε hε ρ := by
  let k := tentHalfWidth φ ε
  let l := flatLength φ ε ρ
  have hk1 : 1 ≤ k := tentHalfWidth_pos hφ hε
  have hl1 : 1 ≤ l := flatLength_pos hφ hε hρ
  have hφpos : 0 < φ := by linarith
  have hsA0 : 0 < (1 : ℝ) / φ := div_pos zero_lt_one hφpos
  have hr0 := Reachable.init (φ := φ) (ε := ε) (ρ := ρ) (1 / φ) hsA0
  -- Phase 1 (rounds `1 .. R`): adversary replots `tentBlocks` during flat honest phase (`R ≤ l`).
  let bs := tentBuildList φ ε hε k
  have hbs_ne : bs ≠ [] := by
    simp only [bs, tentBuildList, tentBlocks, tentUpBlocks, ne_eq, List.map_eq_nil_iff,
      List.append_eq_nil_iff, List.range_eq_nil]
    omega
  have hbs_pos : ∀ p ∈ bs, 1 ≤ p.2 := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨b, hb, rfl⟩
    have hb1 := one_le_space_of_mem_tentBlocks hε hb
    have hgt : 0 < b.space * φ - 1 := by nlinarith
    exact Nat.one_le_iff_ne_zero.mpr (by
      intro h
      have := Nat.ceil_eq_zero.mp h
      linarith)
  have hbs_bound :
      ∀ p ∈ bs, p.1.space ≤ (1 + (p.2 : ℝ)) * (GameState.init (1 / φ) hsA0).advSpace := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨b, _, rfl⟩
    simp only [GameState.init_advSpace]
    have hceil : b.space * φ - 1 ≤ (⌈b.space * φ - 1⌉₊ : ℝ) := Nat.le_ceil _
    rw [mul_one_div, le_div_iff₀ hφpos]
    linarith
  have hbs_fst : bs.map Prod.fst = tentBlocks ε hε k := by
    simp [bs, tentBuildList, List.map_map, Function.comp_def]
  have hR_le : (bs.map Prod.snd).sum * ρ ≤ l := tent_replot_rounds_le_flatLength hφ hε
  have hr1 := reach_build_blocks_by_replot hφ hε hρ bs hbs_pos hr0 (GameState.init_lock _ _)
    (fun h => False.elim (hbs_ne h)) hbs_bound
  -- Phase 2 (rounds `R + 1 .. l`): adversary idles through end of flat honest phase.
  have hr2_raw := reach_const_idle hφ hε (l - (bs.map Prod.snd).sum * ρ) hr1 rfl (fun _ => rfl)
  let st2 : GameState :=
    { round := l
      lock := 0
      advSpace := 1 / φ
      advSpace_pos := hsA0
      honestChain := ⟨flatBlocks l⟩
      forkBase := 0
      advSuffix := tentBlocks ε hε k
      forking := true }
  have hr2 : Reachable φ ε ρ st2 := by
    convert hr2_raw using 1
    refine GameState.ext (by simp [st2]; omega) rfl (by simp [st2]) ?_
      (by simp [st2]) (by simp [st2, hbs_fst]) rfl
    apply Chain.ext
    simp only [st2, flatBlocks, GameState.init_honestChain, Chain.genesis_blocks, List.nil_append,
      GameState.init_advSpace]
    have hblk_eq : (⟨(1 / φ) * φ, mul_pos hsA0 hφpos, 0⟩ : Block) = ⟨1, zero_lt_one, 0⟩ := by
      apply Block.ext
      · field_simp [ne_of_gt hφpos]
      · rfl
    rw [hblk_eq, ← List.replicate_add]
    congr 1
    omega
  -- Phase 3 (rounds `l + 1 .. l + 2k`): honest builds tent, adversary bootstraps `flatBlocks l`
  -- at peak round `l + k`.
  have hr3_raw := reach_tent_honest_with_peak_bootstrap hφ hε hr2 rfl rfl (flatBlocks l)
    (fun b hb => by
      rcases List.mem_replicate.mp hb with ⟨_, rfl⟩
      exact le_rfl)
  refine ⟨_, hr3_raw, ?_, rfl, rfl, rfl, ?_, ?_⟩
  · simp [st2, impossibilityForkLength, l]
  · apply Chain.ext
    simp [st2, chainSTilde, l]
  · apply Chain.ext
    simp [GameState.advChain_blocks, st2, chainS, k, l]

/-! ### Theorem 1 (`thm:main`): Main Impossibility Result -/

/-- Theorem 1 (`thm:main`, §2.6 & Appendix A.1): for every `φ > 1`, `ε > 0`, `ρ ≥ 1`, and every
order-independent chain selection rule `Λ`, there exists an adversary winning the
`(φ, ε, ρ, Λ)`-forking game in `impossibilityForkLength φ ε ρ` steps. -/
theorem impossibility_result {φ ε : ℝ} {ρ : ℕ} (hφ : 1 < φ) (hε : 0 < ε) (hρ : 1 ≤ ρ)
    (Λ : ChainSelectionRule) (hΛ : IsOrderIndependent Λ) :
    CanWin φ ε ρ Λ (impossibilityForkLength φ ε ρ) := by
  have hlenS := length_chainS φ ε hε ρ
  have hlenT := length_chainSTilde φ ε hε ρ
  have hlen_eq : (chainS φ ε hε ρ).length = (chainSTilde φ ε hε ρ).length := by
    rw [hlenS, hlenT]
  have hne := chainS_ne_chainSTilde hφ hε hρ (ρ := ρ)
  have hcpST := commonPrefixLen_chainS_chainSTilde hφ hε hρ (ρ := ρ)
  have hcpTS : (chainSTilde φ ε hε ρ).commonPrefixLen (chainS φ ε hε ρ) = 0 := by
    rw [Chain.commonPrefixLen_comm]; exact hcpST
  have hℓpos : 0 < impossibilityForkLength φ ε ρ := by
    have := flatLength_pos hφ hε hρ
    unfold impossibilityForkLength
    omega
  cases hcase : Λ (chainS φ ε hε ρ) (chainSTilde φ ε hε ρ) with
  | true =>
    rcases adversary_creates_profileSTilde_from_profileS hφ hε hρ with
      ⟨st, hreach, hround, hfork, hlock, hfb, hhon, hadv⟩
    have hpref : st.advPrefix = chainSTilde φ ε hε ρ := by
      apply Chain.ext
      rw [GameState.advPrefix_blocks, ← GameState.advChain_blocks, hadv, hround,
        List.take_of_length_le (by rw [Chain.blocks_length, hlenT])]
    rw [canWin_iff]
    refine ⟨st, ⟨hreach, hfork, hlock, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [hadv, hlenT, hround]
    · rw [hhon, hpref, hcpST, hfb]
    · omega
    · rw [hhon, hpref]; exact hcase
    · rw [Chain.forkLength_eq, hhon, hpref, hcpST, Nat.sub_zero, hlenS]
  | false =>
    have hwin2 : Λ (chainSTilde φ ε hε ρ) (chainS φ ε hε ρ) = true :=
      hΛ.eq_true_of_eq_false hlen_eq hne hcase
    rcases adversary_creates_profileS_from_profileSTilde hφ hε hρ with
      ⟨st, hreach, hround, hfork, hlock, hfb, hhon, hadv⟩
    have hpref : st.advPrefix = chainS φ ε hε ρ := by
      apply Chain.ext
      rw [GameState.advPrefix_blocks, ← GameState.advChain_blocks, hadv, hround,
        List.take_of_length_le (by rw [Chain.blocks_length, hlenS])]
    rw [canWin_iff]
    refine ⟨st, ⟨hreach, hfork, hlock, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [hadv, hlenS, hround]
    · rw [hhon, hpref, hcpTS, hfb]
    · omega
    · rw [hhon, hpref]; exact hwin2
    · rw [Chain.forkLength_eq, hhon, hpref, hcpTS, Nat.sub_zero, hlenT]

end Papers.arxiv_2505_14891
