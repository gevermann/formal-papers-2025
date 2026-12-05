module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Sharuvan, Ahmed Naufal Abdul Hadee,
   "Using Data Redundancy Techniques to Detect and Correct Errors in Logical Data",
   arXiv:2503.15881, https://arxiv.org/abs/2503.15881, DOI:
   https://doi.org/10.1109/ICEST65883.2025.11428699. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
public import CslibFrontier.Probability.IID
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import CslibFrontier.Foundations.Analysis.SpecialFunctions.DescFactorialExp
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.IID.Birthday
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theoretical Collision and Reliability Model (Section IV.A, Equations 4–8, Tables 1–2)

This module formalizes the probabilistic collision and recovery reliability equations derived in
Section IV.A of Sharuvan and Abdul Hadee (`arXiv:2503.15881`, `paper.md` lines 126–208):

- **Equation (4)** (`paper.md` line 129) and **Table 1** (`paper.md` lines 140–148): Single-block
  checksum collision bound `w(n, q) = (2 ^ n - 1) / 2 ^ q`.
- **Equation (5)** (`paper.md` line 169): Multi-block checksum collision term
  `((2 ^ (n * p / c) - 1) / 2 ^ q) * n`.
- **Equation (6)** (`paper.md` line 175): Parity collision probability
  `1 - ∏_{i=0}^{n-1} (1 - i / (d / p))`, proved equal to the exact birthday collision probability
  under `Cslib.Probability.PMF.iid (PMF.uniformOfFintype (Fin M)) n` via
  `Cslib.Probability.PMF.iid_uniformOfFintype_injective`.
- **Equations (7)–(8)** (`paper.md` lines 181–184) and **Table 2** (`paper.md` lines 195–202):
  Combined recovery reliability `1 - Pr(checksum collision) - Pr(parity collision)`.

## Main definitions

- `Papers.arxiv_2503_15881.checksumCollisionSingle` — Equation (4).
- `Papers.arxiv_2503_15881.checksumCollisionProb` — Equation (5).
- `Papers.arxiv_2503_15881.parityCollisionProb` — Equation (6).
- `Papers.arxiv_2503_15881.recoveryReliability` — Equations (7)–(8).

## Main results

- `Papers.arxiv_2503_15881.uniform_checksum_collision_le_eq4` — Exact uniform-checksum collision
  probability over `2 ^ n - 1` trials equals `1 - (1 - 2 ^ (-q)) ^ (2 ^ n - 1)` and is bounded
  above by Equation (4) (`w(n, q)`).
- `Papers.arxiv_2503_15881.checksumCollisionSingle_lt_one_iff` / `_gt_one_of_lt` — Exact domain
  where Equation (4) stays below `1` (`n ≤ q`) vs. exceeds `1` (`q < n`).
- `Papers.arxiv_2503_15881.table1_checksum_collision` — Exact verification of all 9 rows of
  Table 1 (`paper.md` lines 140–148).
- `Papers.arxiv_2503_15881.iid_uniform_parity_collision_eq` — Exact probabilistic derivation of
  Equation (6) from `Cslib.Probability.PMF.iid_uniformOfFintype_injective`.
- `Papers.arxiv_2503_15881.noParityCollision_withoutRepl_ge` — Sampling distinct error bits
  without replacement from `p * M` bits has no-collision probability at least `1 - Eq. (6)`.
- `Papers.arxiv_2503_15881.recoveryReliability_eq_eq8` — Algebraic equivalence of Equations (7)
  and (8).
- `Papers.arxiv_2503_15881.bonferroni_recovery_lower_bound` — Measure-theoretic Bonferroni lower
  bound justifying Equation (7) with exact equality criterion `μ.real (A ∩ B) = 0`.
- `Papers.arxiv_2503_15881.recoveryReliability_mono_*` — Monotonicity of recovery reliability in
  checksum output bits `q`, checksum block count `c`, data size `d`, and parity block count `p`.
- `Papers.arxiv_2503_15881.table2_reliability_predictions` — Rigorous verification of all 8 rows
  of Table 2 (`paper.md` lines 195–202) to full 7-decimal-place precision (`< 5 × 10⁻⁸`).
-/

public section

namespace Papers.arxiv_2503_15881

open Cslib Cslib.Probability.PMF MeasureTheory

/-! ### Equations (4)–(8) Definitions -/

/-- Equation (4) (`paper.md` line 129): Single-block checksum collision formula
`w = (2 ^ n - 1) / 2 ^ q` for `n` bit errors and `q`-bit checksum output. -/
noncomputable def checksumCollisionSingle (n q : ℕ) : ℝ :=
  ((2 ^ n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ q

/-- Equation (5) (`paper.md` line 169): Multi-block checksum collision probability term
`((2 ^ (n * p / c) - 1) / 2 ^ q) * n`. -/
noncomputable def checksumCollisionProb (n p c q : ℕ) : ℝ :=
  ((2 : ℝ) ^ (((n * p : ℕ) : ℝ) / (c : ℝ)) - 1) / (2 : ℝ) ^ q * (n : ℝ)

/-- Equation (6) (`paper.md` line 175): Parity collision probability
`1 - ∏_{i=0}^{n-1} (1 - i / (d / p))`. -/
noncomputable def parityCollisionProb (n : ℕ) (d p : ℝ) : ℝ :=
  1 - ∏ i ∈ Finset.range n, (1 - (i : ℝ) / (d / p))

/-- Equations (7)–(8) (`paper.md` lines 181–184): Theoretical recovery reliability
`1 - Pr(checksum collision) - Pr(parity collision)`. -/
noncomputable def recoveryReliability (n p c q : ℕ) (d : ℝ) : ℝ :=
  1 - checksumCollisionProb n p c q - parityCollisionProb n d p

/-! ### Equation (4) and Table 1 -/

/-- Under `m` independent uniform `q`-bit checksum trials, the exact probability that at least one
trial matches a fixed target checksum `h₀` equals `1 - (1 - 2 ^ (-q)) ^ m`. -/
theorem uniform_checksum_collision_exact (m q : ℕ) (h₀ : BitString q) :
    ((iid (uniformOfFintype (BitString q)) m).toOuterMeasure
      {f : Fin m → BitString q | ∃ j, f j = h₀}).toReal =
      1 - (1 - ((2 : ℝ) ^ q)⁻¹) ^ m := by
  classical
  have hcompl := toOuterMeasure_toReal_add_compl (iid (uniformOfFintype (BitString q)) m)
    {f : Fin m → BitString q | ∀ j, f j ≠ h₀}
  have heq_compl : ({f : Fin m → BitString q | ∀ j, f j ≠ h₀} : Set (Fin m → BitString q))ᶜ =
      {f : Fin m → BitString q | ∃ j, f j = h₀} := by
    ext f
    simp
  rw [heq_compl] at hcompl
  have hno : ((iid (uniformOfFintype (BitString q)) m).toOuterMeasure
      {f : Fin m → BitString q | ∀ j, f j ≠ h₀}).toReal =
      (1 - ((2 : ℝ) ^ q)⁻¹) ^ m := by
    rw [iid_uniformOfFintype, toOuterMeasure_uniformOfFintype_toReal]
    have hcard_univ : Fintype.card (Fin m → BitString q) = (2 ^ q) ^ m := by
      rw [Fintype.card_fun, BitString.card, Fintype.card_fin]
    have hcard_filt : (Finset.univ.filter (fun f : Fin m → BitString q ↦ ∀ j, f j ≠ h₀)).card =
        (2 ^ q - 1) ^ m := by
      have hbi : (Finset.univ.filter (fun f : Fin m → BitString q ↦ ∀ j, f j ≠ h₀)).card =
          Fintype.card (Fin m → {x : BitString q // x ≠ h₀}) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij (fun f hf j ↦ ⟨f j, (Finset.mem_filter.mp hf).2 j⟩)
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
        · intro f₁ _ f₂ _ h
          funext j
          exact congrArg Subtype.val (congrFun h j)
        · intro g _
          refine ⟨fun j ↦ (g j).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ (g j).2⟩, ?_⟩
          funext j
          rfl
      rw [hbi, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
        BitString.card, Fintype.card_unique]
    simp only [Set.mem_ofPred_eq]
    rw [hcard_filt, hcard_univ]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
    have h1le : 1 ≤ 2 ^ q := Nat.one_le_two_pow
    push_cast [Nat.cast_sub h1le]
    rw [← div_pow, sub_div, div_self hpos.ne', one_div]
  linarith

/-- Equation (4) (`paper.md` line 129) is an exact union upper bound on the uniform-checksum
collision probability over `2 ^ n - 1` candidate combinations. -/
theorem uniform_checksum_collision_le_eq4 (n q : ℕ) (h₀ : BitString q) :
    ((iid (uniformOfFintype (BitString q)) (2 ^ n - 1)).toOuterMeasure
      {f : Fin (2 ^ n - 1) → BitString q | ∃ j, f j = h₀}).toReal ≤
      checksumCollisionSingle n q := by
  rw [uniform_checksum_collision_exact, checksumCollisionSingle]
  have hle : -(2 : ℝ) ≤ -((2 : ℝ) ^ q)⁻¹ := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ q := by exact_mod_cast Nat.one_le_two_pow
    have hinv : ((2 : ℝ) ^ q)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    linarith
  have hbern := one_add_mul_le_pow hle (2 ^ n - 1)
  have hrew : (1 : ℝ) + -((2 : ℝ) ^ q)⁻¹ = 1 - ((2 : ℝ) ^ q)⁻¹ := by ring
  rw [hrew] at hbern
  have hdiv : ((2 ^ n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ q =
      ((2 ^ n - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ q)⁻¹ := by
    rw [div_eq_mul_inv]
  linarith

/-- Equation (4) is always nonnegative. -/
theorem checksumCollisionSingle_nonneg (n q : ℕ) : 0 ≤ checksumCollisionSingle n q := by
  unfold checksumCollisionSingle
  positivity

/-- Equation (4) is monotone increasing in the bit error count `n`. -/
@[gcongr]
theorem checksumCollisionSingle_mono_left {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (q : ℕ) :
    checksumCollisionSingle n₁ q ≤ checksumCollisionSingle n₂ q := by
  unfold checksumCollisionSingle
  have hpow : 2 ^ n₁ - 1 ≤ 2 ^ n₂ - 1 := Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) h) 1
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hpow) (by positivity)

/-- Equation (4) is antitone (decreasing) in the checksum output bit width `q`. -/
@[gcongr]
theorem checksumCollisionSingle_anti_right (n : ℕ) {q₁ q₂ : ℕ} (h : q₁ ≤ q₂) :
    checksumCollisionSingle n q₂ ≤ checksumCollisionSingle n q₁ := by
  unfold checksumCollisionSingle
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (by exact_mod_cast Nat.pow_le_pow_right (by decide) h)

/-- Equation (4) satisfies `w(n, q) < 1` if and only if `n ≤ q`. -/
theorem checksumCollisionSingle_lt_one_iff (n q : ℕ) :
    checksumCollisionSingle n q < 1 ↔ n ≤ q := by
  unfold checksumCollisionSingle
  rw [div_lt_one (by positivity)]
  have hnat : ((2 ^ n - 1 : ℕ) : ℝ) < (2 : ℝ) ^ q ↔ 2 ^ n - 1 < 2 ^ q := by
    exact_mod_cast Iff.rfl
  rw [hnat]
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  constructor
  · intro hlt
    have hle : 2 ^ n ≤ 2 ^ q := by omega
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
  · intro hle
    have hp : 2 ^ n ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hle
    omega

/-- Union-bound boundary behavior of Equation (4): when `q < n` and `0 < q`, `w(n, q) > 1` (so
Equation (4) is an expected collision count / union upper bound rather than a bounded probability
in `[0, 1]`; at `q = 0, n = 1` it attains `w(1, 0) = 1`). -/
theorem checksumCollisionSingle_gt_one_of_lt {n q : ℕ} (hq : 0 < q) (h : q < n) :
    1 < checksumCollisionSingle n q := by
  unfold checksumCollisionSingle
  rw [one_lt_div (by positivity)]
  have hpow2 : 2 * 2 ^ q ≤ 2 ^ n := by
    calc 2 * 2 ^ q = 2 ^ (q + 1) := by rw [pow_succ']
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) h
  have h2q : 2 ≤ 2 ^ q := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq
  have hle_sub : 2 * 2 ^ q - 1 ≤ 2 ^ n - 1 := Nat.sub_le_sub_right hpow2 1
  have hlt : 2 ^ q < 2 ^ n - 1 := by omega
  exact_mod_cast hlt

/-- Table 1 (`paper.md` lines 140–148): Exact verification of all 9 combination set sizes
`2 ^ n - 1` and checksum collision probabilities `w = (2 ^ n - 1) / 2 ^ q` (exact for the first
4 dyadic rows and within `10⁻¹⁶` rounding precision for all 5 32-bit rows). -/
theorem table1_checksum_collision :
    (2 ^ 5 - 1 = 31 ∧ checksumCollisionSingle 5 8 = 0.12109375) ∧
    (2 ^ 5 - 1 = 31 ∧ checksumCollisionSingle 5 16 = 0.0004730224609375) ∧
    (2 ^ 10 - 1 = 1023 ∧ checksumCollisionSingle 10 16 = 0.0156097412109375) ∧
    (2 ^ 15 - 1 = 32767 ∧ checksumCollisionSingle 15 16 = 0.4999847412109375) ∧
    (2 ^ 15 - 1 = 32767 ∧ |checksumCollisionSingle 15 32 - 0.0000076291617006| < 1e-16) ∧
    (2 ^ 20 - 1 = 1048575 ∧ |checksumCollisionSingle 20 32 - 0.0002441403921694| < 1e-16) ∧
    (2 ^ 25 - 1 = 33554431 ∧ |checksumCollisionSingle 25 32 - 0.0078124997671694| < 1e-16) ∧
    (2 ^ 26 - 1 = 67108863 ∧ |checksumCollisionSingle 26 32 - 0.0156249997671694| < 1e-16) ∧
    (2 ^ 30 - 1 = 1073741823 ∧ |checksumCollisionSingle 30 32 - 0.2499999997671694| < 1e-16) := by
  unfold checksumCollisionSingle
  norm_num

/-! ### Equation (5) Properties -/

/-- Equation (5) is nonnegative for all parameter choices. -/
theorem checksumCollisionProb_nonneg (n p c q : ℕ) :
    0 ≤ checksumCollisionProb n p c q := by
  unfold checksumCollisionProb
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (((n * p : ℕ) : ℝ) / (c : ℝ)) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hsub : 0 ≤ (2 : ℝ) ^ (((n * p : ℕ) : ℝ) / (c : ℝ)) - 1 := sub_nonneg.mpr h1
  positivity

/-- When `c = p > 0`, Equation (5) specializes to `n * checksumCollisionSingle n q`. -/
theorem checksumCollisionProb_eq_mul_single (n : ℕ) {p : ℕ} (hp : 0 < p) (q : ℕ) :
    checksumCollisionProb n p p q = (n : ℝ) * checksumCollisionSingle n q := by
  unfold checksumCollisionProb checksumCollisionSingle
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hdiv : ((n * p : ℕ) : ℝ) / (p : ℝ) = (n : ℝ) := by
    push_cast
    exact mul_div_cancel_right₀ (n : ℝ) hpR
  rw [hdiv, Real.rpow_natCast]
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  push_cast [Nat.cast_sub h1]
  ring

/-- Equation (5) is monotone increasing in parity block count `p`. -/
theorem checksumCollisionProb_mono_p (n : ℕ) {p₁ p₂ : ℕ} (hp : p₁ ≤ p₂) (c q : ℕ) :
    checksumCollisionProb n p₁ c q ≤ checksumCollisionProb n p₂ c q := by
  unfold checksumCollisionProb
  have hexp : ((n * p₁ : ℕ) : ℝ) / (c : ℝ) ≤ ((n * p₂ : ℕ) : ℝ) / (c : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.mul_le_mul_left n hp)) (Nat.cast_nonneg c)
  have hpow : (2 : ℝ) ^ (((n * p₁ : ℕ) : ℝ) / (c : ℝ)) ≤
      (2 : ℝ) ^ (((n * p₂ : ℕ) : ℝ) / (c : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have hdiv : ((2 : ℝ) ^ (((n * p₁ : ℕ) : ℝ) / (c : ℝ)) - 1) / (2 : ℝ) ^ q ≤
      ((2 : ℝ) ^ (((n * p₂ : ℕ) : ℝ) / (c : ℝ)) - 1) / (2 : ℝ) ^ q :=
    div_le_div_of_nonneg_right (sub_le_sub_right hpow 1) (by positivity)
  exact mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg n)

/-- Equation (5) is antitone (decreasing) in checksum block count `c > 0`. -/
theorem checksumCollisionProb_anti_c (n p : ℕ) {c₁ c₂ : ℕ} (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂)
    (q : ℕ) :
    checksumCollisionProb n p c₂ q ≤ checksumCollisionProb n p c₁ q := by
  unfold checksumCollisionProb
  have hexp : ((n * p : ℕ) : ℝ) / (c₂ : ℝ) ≤ ((n * p : ℕ) : ℝ) / (c₁ : ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr hc₁) (Nat.cast_le.mpr hc)
  have hpow : (2 : ℝ) ^ (((n * p : ℕ) : ℝ) / (c₂ : ℝ)) ≤
      (2 : ℝ) ^ (((n * p : ℕ) : ℝ) / (c₁ : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have hdiv : ((2 : ℝ) ^ (((n * p : ℕ) : ℝ) / (c₂ : ℝ)) - 1) / (2 : ℝ) ^ q ≤
      ((2 : ℝ) ^ (((n * p : ℕ) : ℝ) / (c₁ : ℝ)) - 1) / (2 : ℝ) ^ q :=
    div_le_div_of_nonneg_right (sub_le_sub_right hpow 1) (by positivity)
  exact mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg n)

/-- Equation (5) is antitone (decreasing) in checksum output bit width `q`. -/
theorem checksumCollisionProb_anti_q (n p c : ℕ) {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) :
    checksumCollisionProb n p c q₂ ≤ checksumCollisionProb n p c q₁ := by
  unfold checksumCollisionProb
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (((n * p : ℕ) : ℝ) / (c : ℝ)) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hdiv : ((2 : ℝ) ^ (((n * p : ℕ) : ℝ) / (c : ℝ)) - 1) / (2 : ℝ) ^ q₂ ≤
      ((2 : ℝ) ^ (((n * p : ℕ) : ℝ) / (c : ℝ)) - 1) / (2 : ℝ) ^ q₁ :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr h1) (by positivity)
      (by exact_mod_cast Nat.pow_le_pow_right (by decide) hq)
  exact mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg n)

/-! ### Equation (6): Exact Birthday Collision Probability Derivation -/

private theorem prod_one_sub_div_eq_descFactorial_div_pow (n : ℕ) {M : ℕ} (hM : 0 < M) :
    ∏ i ∈ Finset.range n, (1 - (i : ℝ) / (M : ℝ)) =
      (M.descFactorial n : ℝ) / (M : ℝ) ^ n := by
  have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  by_cases hn : n ≤ M
  · rw [Nat.cast_descFactorial_div_pow (K := ℝ) M n]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hiM : i ≤ M := le_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hi) hn)
    rw [Nat.cast_sub hiM, sub_div, div_self hMR]
  · have hlt : M < n := Nat.lt_of_not_ge hn
    have h0_rhs : M.descFactorial n = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
    have h0_lhs : ∏ i ∈ Finset.range n, (1 - (i : ℝ) / (M : ℝ)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_range.mpr hlt) ?_
      rw [div_self hMR, sub_self]
    rw [h0_lhs, h0_rhs, Nat.cast_zero, zero_div]

/-- Exact probabilistic derivation of Equation (6) (`paper.md` line 175): when `n` error bit
offsets are sampled independently and uniformly across the `M = d / p` bit positions of a parity
block (`Fin M`), the exact probability of a parity collision (`¬ Function.Injective`) equals
`parityCollisionProb n (p * M) p`, proved via
`Cslib.Probability.PMF.iid_uniformOfFintype_injective`. -/
theorem iid_uniform_parity_collision_eq (n : ℕ) {M : ℕ} (hM : 0 < M) {p : ℝ} (hp : p ≠ 0) :
    let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    ((iid (uniformOfFintype (Fin M)) n).toOuterMeasure
      {x : Fin n → Fin M | ¬ Function.Injective x}).toReal =
      parityCollisionProb n (p * (M : ℝ)) p := by
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hc := toOuterMeasure_toReal_add_compl (iid (uniformOfFintype (Fin M)) n)
    {x : Fin n → Fin M | Function.Injective x}
  change ((iid (uniformOfFintype (Fin M)) n).toOuterMeasure
      {x : Fin n → Fin M | Function.Injective x}).toReal +
    ((iid (uniformOfFintype (Fin M)) n).toOuterMeasure
      {x : Fin n → Fin M | ¬ Function.Injective x}).toReal = 1 at hc
  rw [iid_uniformOfFintype_injective, Fintype.card_fin] at hc
  unfold parityCollisionProb
  rw [mul_div_cancel_left₀ (M : ℝ) hp, prod_one_sub_div_eq_descFactorial_div_pow n hM]
  linarith

/-- Exponential birthday lower bound on Equation (6) inherited from
`Cslib.Probability.PMF.one_sub_exp_neg_le_iid_not_injective`. -/
theorem one_sub_exp_neg_le_parityCollisionProb (n : ℕ) {M : ℕ} (hM : 0 < M) {p : ℝ}
    (hp : p ≠ 0) :
    1 - Real.exp (-((n : ℝ) * ((n : ℝ) - 1) / (2 * (M : ℝ)))) ≤
      parityCollisionProb n (p * (M : ℝ)) p := by
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  rw [← iid_uniform_parity_collision_eq n hM hp]
  simpa [Fintype.card_fin] using
    one_sub_exp_neg_le_iid_not_injective (uniformOfFintype (Fin M)) n

/-- Exponential birthday upper bound on Equation (6) for `2 * n ≤ M + 2`, inherited from
`Cslib.Probability.PMF.iid_uniformOfFintype_not_injective_le_one_sub_exp_neg`. -/
theorem parityCollisionProb_le_one_sub_exp_neg {n M : ℕ} (hM : 0 < M) (hn : 2 * n ≤ M + 2)
    {p : ℝ} (hp : p ≠ 0) :
    parityCollisionProb n (p * (M : ℝ)) p ≤
      1 - Real.exp (-((n : ℝ) * ((n : ℝ) - 1) / (M : ℝ))) := by
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  rw [← iid_uniform_parity_collision_eq n hM hp]
  simpa [Fintype.card_fin] using
    iid_uniformOfFintype_not_injective_le_one_sub_exp_neg (α := Fin M)
      (by simpa [Fintype.card_fin] using hn)

/-- Pigeonhole certainty: when the number of errors `n` exceeds the parity block bit length
`M = d / p`, Equation (6) equals `1`. -/
theorem parityCollisionProb_eq_one_of_gt {n M : ℕ} (hM : 0 < M) (hgt : M < n) {p : ℝ}
    (hp : p ≠ 0) :
    parityCollisionProb n (p * (M : ℝ)) p = 1 := by
  unfold parityCollisionProb
  rw [mul_div_cancel_left₀ (M : ℝ) hp, prod_one_sub_div_eq_descFactorial_div_pow n hM,
    Nat.descFactorial_eq_zero_iff_lt.mpr hgt]
  simp

/-- For `n ≤ 1`, no parity collision can occur (`parityCollisionProb = 0`). -/
theorem parityCollisionProb_eq_zero_of_le_one {n : ℕ} (hn : n ≤ 1) (d p : ℝ) :
    parityCollisionProb n d p = 0 := by
  interval_cases n <;> simp [parityCollisionProb]

/-- Comparison with without-replacement error sampling: when `n` distinct bit errors are drawn
uniformly without replacement from `d = p * M` total bits (`1 ≤ p`, `n ≤ M`), the exact
no-parity-collision probability `∏_{i=0}^{n-1} (p * (M - i)) / (p * M - i)` is at least the
with-replacement factor `1 - parityCollisionProb n (p * M) p`. -/
theorem noParityCollision_withoutRepl_ge {n M p : ℕ} (hM : 0 < M) (hp : 1 ≤ p) (hn : n ≤ M) :
    1 - parityCollisionProb n ((p : ℝ) * (M : ℝ)) (p : ℝ) ≤
      ∏ i ∈ Finset.range n,
        (((p : ℝ) * ((M : ℝ) - (i : ℝ))) / ((p : ℝ) * (M : ℝ) - (i : ℝ))) := by
  unfold parityCollisionProb
  have hpne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [sub_sub_cancel, mul_div_cancel_left₀ (M : ℝ) hpne]
  refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) (fun i hi ↦ ?_)
  · have hiM : (i : ℝ) ≤ (M : ℝ) :=
      Nat.cast_le.mpr (le_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hi) hn))
    have : (i : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hMR).mpr hiM
    linarith
  · have hiM : (i : ℝ) < (M : ℝ) := Nat.cast_lt.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hn)
    have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp
    have hpm_gt : (i : ℝ) < (p : ℝ) * (M : ℝ) := by nlinarith
    have hnum_nonneg : 0 ≤ (p : ℝ) * ((M : ℝ) - (i : ℝ)) := by nlinarith
    have hden_pos : 0 < (p : ℝ) * (M : ℝ) - (i : ℝ) := sub_pos.mpr hpm_gt
    have hrew : 1 - (i : ℝ) / (M : ℝ) = ((p : ℝ) * ((M : ℝ) - (i : ℝ))) / ((p : ℝ) * (M : ℝ)) := by
      field_simp [hMR.ne', hpne]
    rw [hrew]
    exact div_le_div_of_nonneg_left hnum_nonneg hden_pos (by linarith [Nat.cast_nonneg (α := ℝ) i])

/-! ### Equations (7)–(8): Algebraic Equivalence, Bonferroni Lower Bound, and Monotonicity -/

/-- Algebraic equivalence of Equation (7) and Equation (8) (`paper.md` lines 181–184). -/
theorem recoveryReliability_eq_eq8 (n p c q : ℕ) (d : ℝ) :
    recoveryReliability n p c q d =
      (∏ i ∈ Finset.range n, (1 - (i : ℝ) / (d / (p : ℝ)))) -
        ((2 : ℝ) ^ (((n * p : ℕ) : ℝ) / (c : ℝ)) - 1) / (2 : ℝ) ^ q * (n : ℝ) := by
  unfold recoveryReliability checksumCollisionProb parityCollisionProb
  ring

/-- Measure-theoretic Bonferroni lower bound justifying Equation (7) (`paper.md` line 181):
for any measurable events `A` (checksum collision) and `B` (parity collision) on a probability
space `(Ω, μ)`, `1 - μ.real A - μ.real B ≤ μ.real (A ∪ B)ᶜ`, with exact equality if and only if
`μ.real (A ∩ B) = 0`. -/
theorem bonferroni_recovery_lower_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    1 - μ.real A - μ.real B ≤ μ.real (A ∪ B)ᶜ ∧
      (1 - μ.real A - μ.real B = μ.real (A ∪ B)ᶜ ↔ μ.real (A ∩ B) = 0) := by
  have hunion : μ.real (A ∪ B) + μ.real (A ∩ B) = μ.real A + μ.real B :=
    measureReal_union_add_inter hB
  have hcompl : μ.real (A ∪ B)ᶜ = 1 - μ.real (A ∪ B) := by
    rw [measureReal_compl (hA.union hB), probReal_univ]
  have hinter_nonneg : 0 ≤ μ.real (A ∩ B) := measureReal_nonneg
  constructor
  · linarith
  · constructor <;> intro h <;> linarith

/-- Equation (8) recovery reliability is monotone increasing in checksum output width `q`. -/
theorem recoveryReliability_mono_q (n p c : ℕ) {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) (d : ℝ) :
    recoveryReliability n p c q₁ d ≤ recoveryReliability n p c q₂ d := by
  unfold recoveryReliability
  linarith [checksumCollisionProb_anti_q n p c hq]

/-- Equation (8) recovery reliability is monotone increasing in checksum block count `c > 0`. -/
theorem recoveryReliability_mono_c (n p : ℕ) {c₁ c₂ : ℕ} (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂)
    (q : ℕ) (d : ℝ) :
    recoveryReliability n p c₁ q d ≤ recoveryReliability n p c₂ q d := by
  unfold recoveryReliability
  linarith [checksumCollisionProb_anti_c n p hc₁ hc q]

/-- Equation (8) recovery reliability is monotone increasing in data bit length `d` whenever
`n ≤ d₁ / p`. -/
theorem recoveryReliability_mono_d (n : ℕ) {p : ℕ} (hp : 0 < p) (c q : ℕ) {d₁ d₂ : ℝ}
    (hd₁ : 0 < d₁) (hd : d₁ ≤ d₂) (hn : (n : ℝ) ≤ d₁ / (p : ℝ)) :
    recoveryReliability n p c q d₁ ≤ recoveryReliability n p c q d₂ := by
  rw [recoveryReliability_eq_eq8, recoveryReliability_eq_eq8]
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hd1p : 0 < d₁ / (p : ℝ) := div_pos hd₁ hpR
  have hle_div : d₁ / (p : ℝ) ≤ d₂ / (p : ℝ) := div_le_div_of_nonneg_right hd hpR.le
  have hprod : ∏ i ∈ Finset.range n, (1 - (i : ℝ) / (d₁ / (p : ℝ))) ≤
      ∏ i ∈ Finset.range n, (1 - (i : ℝ) / (d₂ / (p : ℝ))) := by
    refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) (fun i _ ↦ ?_)
    · have hiR : (i : ℝ) ≤ d₁ / (p : ℝ) :=
        le_trans (Nat.cast_le.mpr (le_of_lt (Finset.mem_range.mp hi))) hn
      have : (i : ℝ) / (d₁ / (p : ℝ)) ≤ 1 := (div_le_one hd1p).mpr hiR
      linarith
    · have : (i : ℝ) / (d₂ / (p : ℝ)) ≤ (i : ℝ) / (d₁ / (p : ℝ)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg i) hd1p hle_div
      linarith
  linarith

/-- Equation (8) recovery reliability is antitone (decreasing) in parity block count `p` whenever
`n ≤ d / p₂` (`paper.md` lines 164, 187, 421: fewer parity blocks give higher reliability). -/
theorem recoveryReliability_anti_p (n : ℕ) {p₁ p₂ : ℕ} (hp₁ : 0 < p₁) (hp : p₁ ≤ p₂)
    (c q : ℕ) {d : ℝ} (hd : 0 < d) (hn : (n : ℝ) ≤ d / (p₂ : ℝ)) :
    recoveryReliability n p₂ c q d ≤ recoveryReliability n p₁ c q d := by
  have hcs := checksumCollisionProb_mono_p n hp c q
  rw [recoveryReliability_eq_eq8, recoveryReliability_eq_eq8]
  have hp1R : (0 : ℝ) < p₁ := Nat.cast_pos.mpr hp₁
  have hp2R : (0 : ℝ) < p₂ := Nat.cast_pos.mpr (lt_of_lt_of_le hp₁ hp)
  have hd2p : 0 < d / (p₂ : ℝ) := div_pos hd hp2R
  have hle_div : d / (p₂ : ℝ) ≤ d / (p₁ : ℝ) :=
    div_le_div_of_nonneg_left hd.le hp1R (Nat.cast_le.mpr hp)
  have hprod : ∏ i ∈ Finset.range n, (1 - (i : ℝ) / (d / (p₂ : ℝ))) ≤
      ∏ i ∈ Finset.range n, (1 - (i : ℝ) / (d / (p₁ : ℝ))) := by
    refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) (fun i _ ↦ ?_)
    · have hiR : (i : ℝ) ≤ d / (p₂ : ℝ) :=
        le_trans (Nat.cast_le.mpr (le_of_lt (Finset.mem_range.mp hi))) hn
      have : (i : ℝ) / (d / (p₂ : ℝ)) ≤ 1 := (div_le_one hd2p).mpr hiR
      linarith
    · have : (i : ℝ) / (d / (p₁ : ℝ)) ≤ (i : ℝ) / (d / (p₂ : ℝ)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg i) hd2p hle_div
      linarith
  unfold checksumCollisionProb at hcs
  linarith

/-! ### Analytic Taylor Sandwich and Rigorous Verification of Table 2 -/

private theorem log_one_sub_le_cubic {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.log (1 - x) ≤ -x - x ^ 2 / 2 - x ^ 3 / 3 := by
  let f : ℝ → ℝ := (fun s ↦ Real.log (1 - s)) +
    (((fun s : ℝ ↦ s) + fun s : ℝ ↦ s ^ 2 / 2) + fun s : ℝ ↦ s ^ 3 / 3)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt f (-(t ^ 3 / (1 - t))) t := by
    intro t ht
    have h1t : 1 - t ≠ 0 := by linarith [ht.2]
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
      (hasDerivAt_id t).const_sub (1 : ℝ)
    have hlog : HasDerivAt (fun s ↦ Real.log (1 - s)) (-1 / (1 - t)) t := by
      simpa [div_eq_mul_inv] using hsub.log h1t
    have h1 : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      simpa using (hasDerivAt_pow 2 t).div_const 2
    have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t := by
      simpa using (hasDerivAt_pow 3 t).div_const 3
    have hsum := hlog.add ((h1.add h2).add h3)
    convert hsum using 1
    field_simp [h1t]
    ring
  have hanti : AntitoneOn f (Set.Icc 0 x) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 x) ?_ ?_ ?_
    · exact fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv t (Set.Ioo_subset_Icc_self ht)).deriv]
      have hpos : 0 < 1 - t := by linarith [ht.2]
      have ht0 : 0 ≤ t := ht.1.le
      have : 0 ≤ t ^ 3 / (1 - t) := by positivity
      linarith
  have hfx : f x ≤ f 0 := hanti (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
  simp only [f, Pi.add_apply, sub_zero, Real.log_one, zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 3 ≠ 0), zero_div, add_zero] at hfx
  linarith

private theorem cubic_div_le_log_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    -x - x ^ 2 / 2 - x ^ 3 / (3 * (1 - x)) ≤ Real.log (1 - x) := by
  let g : ℝ → ℝ := ((fun s ↦ Real.log (1 - s)) +
    ((fun s : ℝ ↦ s) + fun s : ℝ ↦ s ^ 2 / 2)) + fun s : ℝ ↦ s ^ 3 / (3 * (1 - s))
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt g (t ^ 3 / (3 * (1 - t) ^ 2)) t := by
    intro t ht
    have h1t : 1 - t ≠ 0 := by linarith [ht.2]
    have h3t : 3 * (1 - t) ≠ 0 := by positivity
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
      (hasDerivAt_id t).const_sub (1 : ℝ)
    have hlog : HasDerivAt (fun s ↦ Real.log (1 - s)) (-1 / (1 - t)) t := by
      simpa [div_eq_mul_inv] using hsub.log h1t
    have h1 : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      simpa using (hasDerivAt_pow 2 t).div_const 2
    have hnum : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * t ^ 2) t := by
      simpa using hasDerivAt_pow 3 t
    have hden : HasDerivAt (fun s : ℝ ↦ 3 * (1 - s)) (-3) t := by
      simpa using hsub.const_mul 3
    have hrat : HasDerivAt (fun s : ℝ ↦ s ^ 3 / (3 * (1 - s)))
        ((3 * t ^ 2 * (3 * (1 - t)) - t ^ 3 * (-3)) / (3 * (1 - t)) ^ 2) t :=
      hnum.fun_div hden h3t
    have hsum := (hlog.add (h1.add h2)).add hrat
    convert hsum using 1
    field_simp [h1t]
    ring
  have hmono : MonotoneOn g (Set.Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) ?_ ?_ ?_
    · exact fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv t (Set.Ioo_subset_Icc_self ht)).deriv]
      have ht0 : 0 ≤ t := ht.1.le
      positivity
  have hgx : g 0 ≤ g x := hmono (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
  simp only [g, Pi.add_apply, sub_zero, Real.log_one, zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 3 ≠ 0), zero_div, add_zero] at hgx
  linarith

private theorem sum_range_1000_powers :
    (∑ i ∈ Finset.range 1000, (i : ℝ)) = 499500 ∧
      (∑ i ∈ Finset.range 1000, (i : ℝ) ^ 2) = 332833500 ∧
      (∑ i ∈ Finset.range 1000, (i : ℝ) ^ 3) = 249500250000 := by
  have h1 : ∀ n : ℕ, 2 * (∑ i ∈ Finset.range n, (i : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  have h2 : ∀ n : ℕ, 6 * (∑ i ∈ Finset.range n, (i : ℝ) ^ 2) =
      (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  have h3 : ∀ n : ℕ, 4 * (∑ i ∈ Finset.range n, (i : ℝ) ^ 3) =
      ((n : ℝ) * ((n : ℝ) - 1)) ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  refine ⟨?_, ?_, ?_⟩
  · have h := h1 1000; push_cast at h; linarith
  · have h := h2 1000; push_cast at h; linarith
  · have h := h3 1000; push_cast at h; linarith

private noncomputable def expTaylor8Lo (t : ℝ) : ℝ :=
  ∑ m ∈ Finset.range 8, t ^ m / (m.factorial : ℝ)

private noncomputable def expTaylor8Hi (t : ℝ) : ℝ :=
  expTaylor8Lo t + t ^ 8 * 9 / ((Nat.factorial 8 : ℝ) * 8)

private theorem exp_sandwich_quarter {y : ℝ} (hy0 : 0 ≤ y) (hy4 : y ≤ 4) :
    (expTaylor8Lo (y / 4)) ^ 4 ≤ Real.exp y ∧ Real.exp y ≤ (expTaylor8Hi (y / 4)) ^ 4 := by
  have ht0 : 0 ≤ y / 4 := by linarith
  have ht1 : y / 4 ≤ 1 := by linarith
  have hlo : expTaylor8Lo (y / 4) ≤ Real.exp (y / 4) :=
    Real.sum_le_exp_of_nonneg ht0 8
  have hhi : Real.exp (y / 4) ≤ expTaylor8Hi (y / 4) := by
    have hb := Real.exp_bound' ht0 ht1 (by decide : 0 < 8)
    have h9 : ((8 : ℕ) : ℝ) + 1 = 9 := by norm_num
    rw [h9] at hb
    exact hb
  have hlo_nonneg : 0 ≤ expTaylor8Lo (y / 4) :=
    Finset.sum_nonneg fun m _ ↦ div_nonneg (pow_nonneg ht0 m) (Nat.cast_nonneg _)
  have hpow : Real.exp y = (Real.exp (y / 4)) ^ 4 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hpow]
  exact ⟨pow_le_pow_left₀ hlo_nonneg hlo 4, pow_le_pow_left₀ (Real.exp_pos _).le hhi 4⟩

private theorem prod_1000_sandwich {M : ℝ} (hM : 400000 ≤ M) :
    let yLo := 499500 / M + 332833500 / (2 * M ^ 2) + 249500250000 / (3 * M ^ 3)
    let yHi := 499500 / M + 332833500 / (2 * M ^ 2) +
      249500250000 / (3 * M ^ 3 * (1 - 999 / M))
    ((expTaylor8Hi (yHi / 4)) ^ 4)⁻¹ ≤ ∏ i ∈ Finset.range 1000, (1 - (i : ℝ) / M) ∧
      ∏ i ∈ Finset.range 1000, (1 - (i : ℝ) / M) ≤ ((expTaylor8Lo (yLo / 4)) ^ 4)⁻¹ := by
  intro yLo yHi
  have hMpos : 0 < M := by linarith
  have hpos_term : ∀ i ∈ Finset.range 1000, 0 < 1 - (i : ℝ) / M := by
    intro i hi
    have hiR : (i : ℝ) ≤ 999 := by
      have : i ≤ 999 := by have := Finset.mem_range.mp hi; omega
      exact_mod_cast this
    have : (i : ℝ) / M < 1 := (div_lt_one hMpos).mpr (by linarith)
    linarith
  have hprod_eq : ∏ i ∈ Finset.range 1000, (1 - (i : ℝ) / M) =
      Real.exp (∑ i ∈ Finset.range 1000, Real.log (1 - (i : ℝ) / M)) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Real.exp_log (hpos_term i hi)]
  have h1m : 0 < 1 - 999 / M := by
    have : (999 : ℝ) / M < 1 := (div_lt_one hMpos).mpr (by linarith)
    linarith
  have hsums := sum_range_1000_powers
  have hsum_hi : ∑ i ∈ Finset.range 1000, Real.log (1 - (i : ℝ) / M) ≤ -yLo := by
    have hstep : ∑ i ∈ Finset.range 1000, Real.log (1 - (i : ℝ) / M) ≤
        ∑ i ∈ Finset.range 1000,
          (-((i : ℝ) / M) - ((i : ℝ) / M) ^ 2 / 2 - ((i : ℝ) / M) ^ 3 / 3) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi0 : 0 ≤ (i : ℝ) / M := by positivity
      have hi1 : (i : ℝ) / M < 1 := by linarith [hpos_term i hi]
      exact log_one_sub_le_cubic hi0 hi1
    have hrew : ∑ i ∈ Finset.range 1000,
        (-((i : ℝ) / M) - ((i : ℝ) / M) ^ 2 / 2 - ((i : ℝ) / M) ^ 3 / 3) = -yLo := by
      have hterm : ∀ i : ℕ,
          -((i : ℝ) / M) - ((i : ℝ) / M) ^ 2 / 2 - ((i : ℝ) / M) ^ 3 / 3 =
          (-1 / M) * (i : ℝ) + (-1 / (2 * M ^ 2)) * (i : ℝ) ^ 2 +
            (-1 / (3 * M ^ 3)) * (i : ℝ) ^ 3 := by
        intro i; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsums.1, hsums.2.1, hsums.2.2]
      dsimp only [yLo]
      ring
    linarith
  have hsum_lo : -yHi ≤ ∑ i ∈ Finset.range 1000, Real.log (1 - (i : ℝ) / M) := by
    have hstep : ∑ i ∈ Finset.range 1000,
          (-((i : ℝ) / M) - ((i : ℝ) / M) ^ 2 / 2 -
            ((i : ℝ) / M) ^ 3 / (3 * (1 - 999 / M))) ≤
        ∑ i ∈ Finset.range 1000, Real.log (1 - (i : ℝ) / M) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi0 : 0 ≤ (i : ℝ) / M := by positivity
      have hi1 : (i : ℝ) / M < 1 := by linarith [hpos_term i hi]
      have hi999 : (i : ℝ) ≤ 999 := by
        have : i ≤ 999 := by have := Finset.mem_range.mp hi; omega
        exact_mod_cast this
      have hden_le : 1 - 999 / M ≤ 1 - (i : ℝ) / M := by
        have : (i : ℝ) / M ≤ 999 / M := div_le_div_of_nonneg_right hi999 hMpos.le
        linarith
      have hfrac : ((i : ℝ) / M) ^ 3 / (3 * (1 - (i : ℝ) / M)) ≤
          ((i : ℝ) / M) ^ 3 / (3 * (1 - 999 / M)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      linarith [cubic_div_le_log_one_sub hi0 hi1]
    have hrew : ∑ i ∈ Finset.range 1000,
        (-((i : ℝ) / M) - ((i : ℝ) / M) ^ 2 / 2 -
          ((i : ℝ) / M) ^ 3 / (3 * (1 - 999 / M))) = -yHi := by
      have hterm : ∀ i : ℕ,
          -((i : ℝ) / M) - ((i : ℝ) / M) ^ 2 / 2 -
            ((i : ℝ) / M) ^ 3 / (3 * (1 - 999 / M)) =
          (-1 / M) * (i : ℝ) + (-1 / (2 * M ^ 2)) * (i : ℝ) ^ 2 +
            (-1 / (3 * M ^ 3 * (1 - 999 / M))) * (i : ℝ) ^ 3 := by
        intro i; field_simp [hMpos.ne', h1m.ne']; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsums.1, hsums.2.1, hsums.2.2]
      dsimp only [yHi]
      ring
    linarith
  have hyLo0 : 0 ≤ yLo := by positivity
  have hyLo4 : yLo ≤ 4 := by
    have h1 : (499500 : ℝ) / M ≤ 499500 / 400000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hM
    have h2 : (332833500 : ℝ) / (2 * M ^ 2) ≤ 332833500 / (2 * 400000 ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    have h3 : (249500250000 : ℝ) / (3 * M ^ 3) ≤ 249500250000 / (3 * 400000 ^ 3) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    dsimp only [yLo]
    linarith
  have hyHi0 : 0 ≤ yHi := by positivity
  have hyHi4 : yHi ≤ 4 := by
    have h1 : (499500 : ℝ) / M ≤ 499500 / 400000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hM
    have h2 : (332833500 : ℝ) / (2 * M ^ 2) ≤ 332833500 / (2 * 400000 ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    have h1m_ge : (1 : ℝ) - 999 / 400000 ≤ 1 - 999 / M := by
      have : (999 : ℝ) / M ≤ 999 / 400000 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hM
      linarith
    have hden_ge : 3 * (400000 : ℝ) ^ 3 * (1 - 999 / 400000) ≤ 3 * M ^ 3 * (1 - 999 / M) := by
      have hM3 : (400000 : ℝ) ^ 3 ≤ M ^ 3 := by nlinarith
      nlinarith
    have h3 : (249500250000 : ℝ) / (3 * M ^ 3 * (1 - 999 / M)) ≤
        249500250000 / (3 * 400000 ^ 3 * (1 - 999 / 400000)) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_ge
    dsimp only [yHi]
    linarith
  have hsLo := exp_sandwich_quarter hyLo0 hyLo4
  have hsHi := exp_sandwich_quarter hyHi0 hyHi4
  have hlo_pos : 0 < (expTaylor8Lo (yLo / 4)) ^ 4 := by
    have ht0 : 0 ≤ yLo / 4 := by linarith
    have h1le : 1 ≤ expTaylor8Lo (yLo / 4) := by
      unfold expTaylor8Lo
      have : ∑ m ∈ Finset.range 8, (yLo / 4) ^ m / (m.factorial : ℝ) =
          1 + ∑ m ∈ Finset.range 7, (yLo / 4) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
        rw [Finset.sum_range_succ', add_comm]
        simp
      rw [this]
      have hnn : 0 ≤ ∑ m ∈ Finset.range 7, (yLo / 4) ^ (m + 1) / ((m + 1).factorial : ℝ) :=
        Finset.sum_nonneg fun m _ ↦ by positivity
      linarith
    positivity
  rw [hprod_eq]
  constructor
  · calc ((expTaylor8Hi (yHi / 4)) ^ 4)⁻¹
        ≤ (Real.exp yHi)⁻¹ := inv_anti₀ (Real.exp_pos _) hsHi.2
      _ = Real.exp (-yHi) := (Real.exp_neg yHi).symm
      _ ≤ Real.exp (∑ i ∈ Finset.range 1000, Real.log (1 - (i : ℝ) / M)) :=
        Real.exp_le_exp.mpr hsum_lo
  · calc Real.exp (∑ i ∈ Finset.range 1000, Real.log (1 - (i : ℝ) / M))
        ≤ Real.exp (-yLo) := Real.exp_le_exp.mpr hsum_hi
      _ = (Real.exp yLo)⁻¹ := Real.exp_neg yLo
      _ ≤ ((expTaylor8Lo (yLo / 4)) ^ 4)⁻¹ := inv_anti₀ hlo_pos hsLo.1

private theorem table2_row_bound {p c : ℕ} {target : ℝ} (hp : 0 < p) (hc : 0 < c)
    (hM : 400000 ≤ (8000000 : ℝ) / (p : ℝ))
    (heHi : ((1000 * p : ℕ) : ℝ) / (c : ℝ) * 0.6931471808 ≤ 4)
    (hlo_check :
      let M : ℝ := 8000000 / (p : ℝ)
      let yHi := 499500 / M + 332833500 / (2 * M ^ 2) +
        249500250000 / (3 * M ^ 3 * (1 - 999 / M))
      let eHi := ((1000 * p : ℕ) : ℝ) / (c : ℝ) * 0.6931471808
      target - 5e-8 < ((expTaylor8Hi (yHi / 4)) ^ 4)⁻¹ -
        ((expTaylor8Hi (eHi / 4)) ^ 4 - 1) / 65536 * 1000)
    (hhi_check :
      let M : ℝ := 8000000 / (p : ℝ)
      let yLo := 499500 / M + 332833500 / (2 * M ^ 2) + 249500250000 / (3 * M ^ 3)
      let eLo := ((1000 * p : ℕ) : ℝ) / (c : ℝ) * 0.6931471803
      ((expTaylor8Lo (yLo / 4)) ^ 4)⁻¹ -
        ((expTaylor8Lo (eLo / 4)) ^ 4 - 1) / 65536 * 1000 < target + 5e-8) :
    |recoveryReliability 1000 p c 16 8000000 - target| < 5e-8 := by
  rw [recoveryReliability_eq_eq8]
  have hprod := prod_1000_sandwich hM
  set e : ℝ := ((1000 * p : ℕ) : ℝ) / (c : ℝ) * Real.log 2
  set eLo : ℝ := ((1000 * p : ℕ) : ℝ) / (c : ℝ) * 0.6931471803
  set eHi : ℝ := ((1000 * p : ℕ) : ℝ) / (c : ℝ) * 0.6931471808
  have hratio_pos : 0 < ((1000 * p : ℕ) : ℝ) / (c : ℝ) := by
    have : 0 < 1000 * p := Nat.mul_pos (by decide) hp
    exact div_pos (Nat.cast_pos.mpr this) (Nat.cast_pos.mpr hc)
  have heLo_le : eLo ≤ e := by
    exact mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hratio_pos.le
  have he_leHi : e ≤ eHi := by
    exact mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le hratio_pos.le
  have heLo0 : 0 ≤ eLo := by positivity
  have heLo4 : eLo ≤ 4 := le_trans (le_trans heLo_le he_leHi) heHi
  have heHi0 : 0 ≤ eHi := by positivity
  have hrpow : (2 : ℝ) ^ (((1000 * p : ℕ) : ℝ) / (c : ℝ)) = Real.exp e := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    dsimp only [e]
    ring
  have hpow_lo : (expTaylor8Lo (eLo / 4)) ^ 4 ≤ Real.exp e :=
    le_trans (exp_sandwich_quarter heLo0 heLo4).1 (Real.exp_le_exp.mpr heLo_le)
  have hpow_hi : Real.exp e ≤ (expTaylor8Hi (eHi / 4)) ^ 4 :=
    le_trans (Real.exp_le_exp.mpr he_leHi) (exp_sandwich_quarter heHi0 heHi).2
  have h16 : (2 : ℝ) ^ (16 : ℕ) = 65536 := by norm_num
  have h1000 : ((1000 : ℕ) : ℝ) = 1000 := by norm_num
  rw [hrpow, h16, h1000]
  dsimp only at hprod hlo_check hhi_check
  have hprod1 := hprod.1
  have hprod2 := hprod.2
  rw [abs_lt]
  constructor <;> linarith

/-- Table 2 (`paper.md` lines 195–202): Rigorous verification of all 8 theoretical reliability
predictions (`d = 8 * 10 ^ 6` bits, `q = 16`, `n = 1000`) to full 7-decimal-place precision
(`< 5 × 10⁻⁸`). -/
theorem table2_reliability_predictions :
    |recoveryReliability 1000 2 15625 16 8000000 - 0.8811824| < 5e-8 ∧
    |recoveryReliability 1000 2 7813 16 8000000 - 0.8796356| < 5e-8 ∧
    |recoveryReliability 1000 5 15625 16 8000000 - 0.7280075| < 5e-8 ∧
    |recoveryReliability 1000 5 7813 16 8000000 - 0.7232780| < 5e-8 ∧
    |recoveryReliability 1000 10 15625 16 8000000 - 0.5269373| < 5e-8 ∧
    |recoveryReliability 1000 10 7813 16 8000000 - 0.5136633| < 5e-8 ∧
    |recoveryReliability 1000 20 15625 16 8000000 - 0.2647691| < 5e-8 ∧
    |recoveryReliability 1000 20 7813 16 8000000 - 0.2118513| < 5e-8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply table2_row_bound (by decide) (by decide) (by norm_num) (by norm_num) <;>
      simp only [expTaylor8Hi, expTaylor8Lo, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty] <;> norm_num
  · apply table2_row_bound (by decide) (by decide) (by norm_num) (by norm_num) <;>
      simp only [expTaylor8Hi, expTaylor8Lo, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty] <;> norm_num
  · apply table2_row_bound (by decide) (by decide) (by norm_num) (by norm_num) <;>
      simp only [expTaylor8Hi, expTaylor8Lo, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty] <;> norm_num
  · apply table2_row_bound (by decide) (by decide) (by norm_num) (by norm_num) <;>
      simp only [expTaylor8Hi, expTaylor8Lo, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty] <;> norm_num
  · apply table2_row_bound (by decide) (by decide) (by norm_num) (by norm_num) <;>
      simp only [expTaylor8Hi, expTaylor8Lo, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty] <;> norm_num
  · apply table2_row_bound (by decide) (by decide) (by norm_num) (by norm_num) <;>
      simp only [expTaylor8Hi, expTaylor8Lo, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty] <;> norm_num
  · apply table2_row_bound (by decide) (by decide) (by norm_num) (by norm_num) <;>
      simp only [expTaylor8Hi, expTaylor8Lo, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty] <;> norm_num
  · apply table2_row_bound (by decide) (by decide) (by norm_num) (by norm_num) <;>
      simp only [expTaylor8Hi, expTaylor8Lo, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty] <;> norm_num

/-- Section IV.A (`paper.md` line 187): Combining Table 2 row 6 (`p = 10`, `c = 7813`, `q = 16`,
`d = 8 * 10 ^ 6`, `n = 1000`) with Table 3 confirms over `51%` theoretical reliability (`> 0.51`)
using under `11.6%` redundant data (`925008 / 8000000 < 0.116`). -/
theorem fiftyone_percent_reliability_at_eleven_point_six_redundancy :
    0.51 < recoveryReliability 1000 10 7813 16 8000000 ∧
      ((16 * 7813 + 8000000 / 10 : ℕ) : ℝ) / 8000000 < 0.116 := by
  have hrow := table2_reliability_predictions.2.2.2.2.2.1
  rw [abs_lt] at hrow
  constructor
  · linarith
  · norm_num

end Papers.arxiv_2503_15881
